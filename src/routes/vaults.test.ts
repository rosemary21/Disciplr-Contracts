import express from 'express';
import request from 'supertest';
import { createVaultsRouter } from './vaults';
import { type IdempotencyRecord } from '../services/idempotency';

function buildApp(store?: Map<string, IdempotencyRecord>) {
  const app = express();
  app.use(express.json());
  app.use('/api/vaults', createVaultsRouter(store));
  return app;
}

const BASE_BODY = {
  creator: 'GABC123STELLARADDRESS',
  amount: 1_000_000,
  startTimestamp: 1_700_000_000,
  endTimestamp: 1_700_086_400,
  milestoneHash: 'abc123def456abc123def456abc123def456abc123def456abc123def456abcd',
  successDestination: 'GSUCCESS_ADDR',
  failureDestination: 'GFAILURE_ADDR',
};

// ---------------------------------------------------------------------------
// Idempotency-Key header validation
// ---------------------------------------------------------------------------

describe('POST /api/vaults — Idempotency-Key validation', () => {
  let app: ReturnType<typeof buildApp>;

  beforeEach(() => {
    app = buildApp(new Map());
  });

  it('returns 400 when Idempotency-Key header is absent', async () => {
    const res = await request(app).post('/api/vaults').send(BASE_BODY);
    expect(res.status).toBe(400);
    expect(res.body.error).toMatch(/Missing/i);
  });

  it('returns 400 for an empty Idempotency-Key value', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', '')
      .send(BASE_BODY);
    expect(res.status).toBe(400);
  });

  it('returns 400 for a key that is 256 characters long', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'a'.repeat(256))
      .send(BASE_BODY);
    expect(res.status).toBe(400);
    expect(res.body.error).toMatch(/255/);
  });

  it('returns 400 for a key containing a forward slash', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'key/invalid')
      .send(BASE_BODY);
    expect(res.status).toBe(400);
  });

  it('returns 400 for a key containing whitespace', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'bad key')
      .send(BASE_BODY);
    expect(res.status).toBe(400);
  });

  it('accepts a 255-character key', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'a'.repeat(255))
      .send(BASE_BODY);
    expect(res.status).toBe(201);
  });

  it('accepts a UUID-formatted key', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', '550e8400-e29b-41d4-a716-446655440000')
      .send(BASE_BODY);
    expect(res.status).toBe(201);
  });
});

// ---------------------------------------------------------------------------
// Request body validation
// ---------------------------------------------------------------------------

describe('POST /api/vaults — body validation', () => {
  let app: ReturnType<typeof buildApp>;

  beforeEach(() => {
    app = buildApp(new Map());
  });

  it('returns 400 when creator is missing', async () => {
    const { creator, ...body } = BASE_BODY;
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'missing-creator')
      .send(body);
    expect(res.status).toBe(400);
    expect(res.body.error).toMatch(/Missing required fields/i);
  });

  it('returns 400 when milestoneHash is missing', async () => {
    const { milestoneHash, ...body } = BASE_BODY;
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'missing-hash')
      .send(body);
    expect(res.status).toBe(400);
  });

  it('returns 400 when successDestination is missing', async () => {
    const { successDestination, ...body } = BASE_BODY;
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'missing-success')
      .send(body);
    expect(res.status).toBe(400);
  });
});

// ---------------------------------------------------------------------------
// Successful vault creation
// ---------------------------------------------------------------------------

describe('POST /api/vaults — successful creation', () => {
  let app: ReturnType<typeof buildApp>;

  beforeEach(() => {
    app = buildApp(new Map());
  });

  it('returns 201 with vault details on the first call', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'create-001')
      .send(BASE_BODY);
    expect(res.status).toBe(201);
    expect(res.body).toMatchObject({
      creator: BASE_BODY.creator,
      amount: BASE_BODY.amount,
      status: 'Active',
      idempotency: { replayed: false },
    });
    expect(typeof res.body.vaultId).toBe('number');
  });

  it('includes an optional verifier when supplied', async () => {
    const bodyWithVerifier = { ...BASE_BODY, verifier: 'GVERIFIER' };
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'with-verifier')
      .send(bodyWithVerifier);
    expect(res.status).toBe(201);
    expect(res.body.verifier).toBe('GVERIFIER');
  });

  it('omits verifier field when not provided', async () => {
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'no-verifier')
      .send(BASE_BODY);
    expect(res.status).toBe(201);
    expect(res.body.verifier).toBeUndefined();
  });
});

// ---------------------------------------------------------------------------
// Replay behavior (same key + identical payload)
// ---------------------------------------------------------------------------

describe('POST /api/vaults — replay semantics', () => {
  let app: ReturnType<typeof buildApp>;

  beforeEach(() => {
    app = buildApp(new Map());
  });

  it('returns 200 with idempotency.replayed = true on the second identical request', async () => {
    const KEY = 'replay-key';

    const first = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', KEY)
      .send(BASE_BODY);
    expect(first.status).toBe(201);

    const second = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', KEY)
      .send(BASE_BODY);
    expect(second.status).toBe(200);
    expect(second.body.idempotency.replayed).toBe(true);
  });

  it('replay returns the same vaultId as the original response', async () => {
    const KEY = 'consistent-id';

    const first = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', KEY)
      .send(BASE_BODY);

    const second = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', KEY)
      .send(BASE_BODY);

    expect(second.body.vaultId).toBe(first.body.vaultId);
  });

  it('multiple replays all return idempotency.replayed = true', async () => {
    const KEY = 'multi-replay';
    await request(app).post('/api/vaults').set('Idempotency-Key', KEY).send(BASE_BODY);

    for (let i = 0; i < 3; i++) {
      const res = await request(app)
        .post('/api/vaults')
        .set('Idempotency-Key', KEY)
        .send(BASE_BODY);
      expect(res.body.idempotency.replayed).toBe(true);
    }
  });

  it('payload key order does not affect replay detection', async () => {
    const KEY = 'key-order';
    await request(app).post('/api/vaults').set('Idempotency-Key', KEY).send(BASE_BODY);

    // Same payload with keys in a different order
    const reordered = {
      failureDestination: BASE_BODY.failureDestination,
      creator: BASE_BODY.creator,
      milestoneHash: BASE_BODY.milestoneHash,
      amount: BASE_BODY.amount,
      endTimestamp: BASE_BODY.endTimestamp,
      startTimestamp: BASE_BODY.startTimestamp,
      successDestination: BASE_BODY.successDestination,
    };
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', KEY)
      .send(reordered);
    expect(res.status).toBe(200);
    expect(res.body.idempotency.replayed).toBe(true);
  });
});

// ---------------------------------------------------------------------------
// Conflict behavior (same key + different payload)
// ---------------------------------------------------------------------------

describe('POST /api/vaults — conflict semantics', () => {
  let app: ReturnType<typeof buildApp>;

  beforeEach(() => {
    app = buildApp(new Map());
  });

  it('returns 409 when the same key is reused with a different amount', async () => {
    await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'conflict-key')
      .send(BASE_BODY);

    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'conflict-key')
      .send({ ...BASE_BODY, amount: 99_999 });

    expect(res.status).toBe(409);
    expect(res.body.idempotency.conflict).toBe(true);
  });

  it('409 body contains an informative error message', async () => {
    await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'conflict-msg')
      .send(BASE_BODY);

    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'conflict-msg')
      .send({ ...BASE_BODY, milestoneHash: 'different-hash-00000000000000000000000000000000' });

    expect(res.body.error).toMatch(/payload|Conflict/i);
  });

  it('returns 409 when milestone hash is changed for the same key', async () => {
    await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'hash-conflict')
      .send(BASE_BODY);

    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'hash-conflict')
      .send({ ...BASE_BODY, milestoneHash: 'aaaa1111aaaa1111aaaa1111aaaa1111aaaa1111aaaa1111aaaa1111aaaa1111' });

    expect(res.status).toBe(409);
  });
});

// ---------------------------------------------------------------------------
// Key independence
// ---------------------------------------------------------------------------

describe('POST /api/vaults — key independence', () => {
  let app: ReturnType<typeof buildApp>;

  beforeEach(() => {
    app = buildApp(new Map());
  });

  it('two different keys with the same payload each produce a 201', async () => {
    const a = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'key-alpha')
      .send(BASE_BODY);

    const b = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'key-beta')
      .send(BASE_BODY);

    expect(a.status).toBe(201);
    expect(b.status).toBe(201);
    expect(a.body.vaultId).not.toBe(b.body.vaultId);
  });
});

// ---------------------------------------------------------------------------
// Security: cross-user isolation
// ---------------------------------------------------------------------------

describe('POST /api/vaults — cross-user isolation', () => {
  let app: ReturnType<typeof buildApp>;

  beforeEach(() => {
    app = buildApp(new Map());
  });

  it('userB gets a fresh 201 even when userA already used the same key', async () => {
    // userA creates a vault
    await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'shared-key')
      .send({ ...BASE_BODY, creator: 'USER_A_ADDRESS' });

    // userB uses the same idempotency key under a different creator namespace
    const res = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'shared-key')
      .send({ ...BASE_BODY, creator: 'USER_B_ADDRESS' });

    expect(res.status).toBe(201);
    expect(res.body.idempotency.replayed).toBe(false);
  });

  it('userA replay still works independently after userB used the same key', async () => {
    const bodyA = { ...BASE_BODY, creator: 'USER_A_ADDRESS' };
    const bodyB = { ...BASE_BODY, creator: 'USER_B_ADDRESS' };

    await request(app).post('/api/vaults').set('Idempotency-Key', 'k').send(bodyA);
    await request(app).post('/api/vaults').set('Idempotency-Key', 'k').send(bodyB);

    // userA's replay should still be idempotent
    const replayA = await request(app)
      .post('/api/vaults')
      .set('Idempotency-Key', 'k')
      .send(bodyA);
    expect(replayA.status).toBe(200);
    expect(replayA.body.idempotency.replayed).toBe(true);
  });
});
