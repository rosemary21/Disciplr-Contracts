import {
  validateKey,
  hashPayload,
  check,
  save,
  clearAll,
  TTL_MS,
  type IdempotencyStore,
  type IdempotencyRecord,
} from '../services/idempotency';

// Each test gets a fresh in-memory store to guarantee isolation.
function freshStore(): IdempotencyStore {
  return new Map<string, IdempotencyRecord>();
}

// ---------------------------------------------------------------------------
// validateKey
// ---------------------------------------------------------------------------

describe('validateKey', () => {
  it('returns null for a valid UUID-style key', () => {
    expect(validateKey('550e8400-e29b-41d4-a716-446655440000')).toBeNull();
  });

  it('returns null for a short alphanumeric key', () => {
    expect(validateKey('abc123')).toBeNull();
  });

  it('returns null for a key with underscores and hyphens', () => {
    expect(validateKey('vault_create-2024')).toBeNull();
  });

  it('returns null for a single-character key', () => {
    expect(validateKey('z')).toBeNull();
  });

  it('returns null for a 255-character key', () => {
    expect(validateKey('a'.repeat(255))).toBeNull();
  });

  it('returns an error for undefined', () => {
    expect(validateKey(undefined)).toMatch(/Missing/i);
  });

  it('returns an error for an empty string', () => {
    expect(validateKey('')).toMatch(/Missing/i);
  });

  it('returns an error for a whitespace-only key', () => {
    expect(validateKey('   ')).toMatch(/Missing|Invalid/i);
  });

  it('returns an error for a 256-character key', () => {
    const err = validateKey('a'.repeat(256));
    expect(err).not.toBeNull();
    expect(err).toMatch(/255/);
  });

  it('returns an error for a key containing slashes', () => {
    expect(validateKey('key/invalid')).not.toBeNull();
  });

  it('returns an error for a key containing spaces', () => {
    expect(validateKey('key with spaces')).not.toBeNull();
  });

  it('returns an error for a key containing unicode characters', () => {
    expect(validateKey('key-ü-invalid')).not.toBeNull();
  });

  it('returns an error for a key containing a dot', () => {
    expect(validateKey('key.name')).not.toBeNull();
  });
});

// ---------------------------------------------------------------------------
// hashPayload
// ---------------------------------------------------------------------------

describe('hashPayload', () => {
  it('produces a 64-character lowercase hex string', () => {
    expect(hashPayload({ amount: 100 })).toMatch(/^[a-f0-9]{64}$/);
  });

  it('is deterministic across calls', () => {
    const payload = { creator: 'GABC', amount: 500, milestoneHash: 'abc' };
    expect(hashPayload(payload)).toBe(hashPayload(payload));
  });

  it('produces the same hash regardless of key insertion order', () => {
    const a = { b: 2, a: 1, c: 3 };
    const b = { c: 3, a: 1, b: 2 };
    expect(hashPayload(a)).toBe(hashPayload(b));
  });

  it('sorts nested object keys recursively', () => {
    const a = { outer: { b: 2, a: 1 } };
    const b = { outer: { a: 1, b: 2 } };
    expect(hashPayload(a)).toBe(hashPayload(b));
  });

  it('produces different hashes for different payloads', () => {
    expect(hashPayload({ amount: 100 })).not.toBe(hashPayload({ amount: 200 }));
  });

  it('handles null values without throwing', () => {
    expect(() => hashPayload(null)).not.toThrow();
  });

  it('treats arrays as order-sensitive (not sorted)', () => {
    expect(hashPayload([1, 2, 3])).not.toBe(hashPayload([3, 2, 1]));
  });

  it('treats identical arrays as identical hashes', () => {
    expect(hashPayload([1, 2, 3])).toBe(hashPayload([1, 2, 3]));
  });

  it('distinguishes string from number values', () => {
    expect(hashPayload({ amount: '100' })).not.toBe(hashPayload({ amount: 100 }));
  });
});

// ---------------------------------------------------------------------------
// check — new request
// ---------------------------------------------------------------------------

describe('check: new request', () => {
  it('returns "new" when no record exists for the key', () => {
    const store = freshStore();
    expect(check('userA', 'key1', 'hash1', store).kind).toBe('new');
  });

  it('returns "new" for a different namespace even if key and hash match', () => {
    const store = freshStore();
    save('userA', 'key1', 'hash1', { statusCode: 201, body: {} }, store);
    expect(check('userB', 'key1', 'hash1', store).kind).toBe('new');
  });
});

// ---------------------------------------------------------------------------
// check — replay
// ---------------------------------------------------------------------------

describe('check: replay', () => {
  it('returns "replay" when same namespace + key + hash are presented again', () => {
    const store = freshStore();
    const response = { statusCode: 201, body: { vaultId: 1 } };
    save('userA', 'key1', 'hash1', response, store);
    const outcome = check('userA', 'key1', 'hash1', store);
    expect(outcome.kind).toBe('replay');
  });

  it('the replay result carries the exact cached response body', () => {
    const store = freshStore();
    const body = { vaultId: 99, status: 'Active', creator: 'GABC' };
    save('userA', 'vault-key', 'somehash', { statusCode: 201, body }, store);
    const outcome = check('userA', 'vault-key', 'somehash', store);
    expect(outcome.kind).toBe('replay');
    if (outcome.kind === 'replay') {
      expect(outcome.cached.body).toEqual(body);
      expect(outcome.cached.statusCode).toBe(201);
    }
  });

  it('does not mutate the stored response on replay', () => {
    const store = freshStore();
    const response = { statusCode: 201, body: { vaultId: 5 } };
    save('ns', 'k', 'h', response, store);
    check('ns', 'k', 'h', store);
    const outcome = check('ns', 'k', 'h', store);
    expect(outcome.kind).toBe('replay');
    if (outcome.kind === 'replay') {
      expect(outcome.cached.body).toEqual({ vaultId: 5 });
    }
  });
});

// ---------------------------------------------------------------------------
// check — conflict
// ---------------------------------------------------------------------------

describe('check: conflict', () => {
  it('returns "conflict" when the same key is used with a different payload hash', () => {
    const store = freshStore();
    save('userA', 'key1', 'hash1', { statusCode: 201, body: {} }, store);
    expect(check('userA', 'key1', 'hash2', store).kind).toBe('conflict');
  });

  it('returns "conflict" even if the second hash is nearly identical', () => {
    const store = freshStore();
    save('userA', 'key1', 'aaa', { statusCode: 201, body: {} }, store);
    expect(check('userA', 'key1', 'aab', store).kind).toBe('conflict');
  });
});

// ---------------------------------------------------------------------------
// Namespace isolation (cross-user leakage and response poisoning)
// ---------------------------------------------------------------------------

describe('namespace isolation', () => {
  it('two users with the same key are completely independent (no cross-leakage)', () => {
    const store = freshStore();
    save('userA', 'shared-key', 'hashA', { statusCode: 201, body: { vaultId: 1 } }, store);

    const outcome = check('userB', 'shared-key', 'hashA', store);
    expect(outcome.kind).toBe('new');
  });

  it('same namespace + same key → replay', () => {
    const store = freshStore();
    save('userA', 'k', 'h', { statusCode: 201, body: {} }, store);
    expect(check('userA', 'k', 'h', store).kind).toBe('replay');
  });

  it('prevents response poisoning: attacker replay does not surface under victim namespace', () => {
    const store = freshStore();
    // Attacker stores a fabricated response under their own namespace
    save('attacker', 'target-key', 'hashA', { statusCode: 201, body: { vaultId: 999 } }, store);

    // Victim using the same idempotency key should NOT receive the attacker's cached data
    const outcome = check('victim', 'target-key', 'hashA', store);
    expect(outcome.kind).toBe('new');
  });

  it('attacker cannot trigger a conflict in victim namespace', () => {
    const store = freshStore();
    save('attacker', 'shared-key', 'hashA', { statusCode: 201, body: {} }, store);

    // Victim's first-ever use of this key should be "new", not "conflict"
    expect(check('victim', 'shared-key', 'hashB', store).kind).toBe('new');
  });
});

// ---------------------------------------------------------------------------
// TTL eviction
// ---------------------------------------------------------------------------

describe('TTL eviction', () => {
  it('treats an expired record as a new request', () => {
    const store = freshStore();
    // Directly insert a record that is past its TTL
    store.set('userA\0expiredKey', {
      payloadHash: 'somehash',
      response: { statusCode: 201, body: {} },
      createdAt: Date.now() - TTL_MS - 1000,
    });

    expect(check('userA', 'expiredKey', 'somehash', store).kind).toBe('new');
  });

  it('does not evict a fresh record', () => {
    const store = freshStore();
    save('userA', 'freshKey', 'hash', { statusCode: 201, body: { vaultId: 1 } }, store);
    expect(check('userA', 'freshKey', 'hash', store).kind).toBe('replay');
  });

  it('removes the expired key from the store after eviction', () => {
    const store = freshStore();
    store.set('ns\0k', {
      payloadHash: 'h',
      response: { statusCode: 201, body: {} },
      createdAt: Date.now() - TTL_MS - 1,
    });
    check('ns', 'k', 'h', store);
    expect(store.size).toBe(0);
  });
});

// ---------------------------------------------------------------------------
// clearAll
// ---------------------------------------------------------------------------

describe('clearAll', () => {
  it('empties the provided store', () => {
    const store = freshStore();
    save('userA', 'k1', 'h1', { statusCode: 201, body: {} }, store);
    save('userB', 'k2', 'h2', { statusCode: 201, body: {} }, store);
    clearAll(store);
    expect(store.size).toBe(0);
  });

  it('subsequent checks return "new" after clearAll', () => {
    const store = freshStore();
    save('ns', 'key', 'hash', { statusCode: 201, body: { vaultId: 1 } }, store);
    clearAll(store);
    expect(check('ns', 'key', 'hash', store).kind).toBe('new');
  });
});

// ---------------------------------------------------------------------------
// End-to-end service flow: vault_created event deduplication
// ---------------------------------------------------------------------------

describe('vault creation event deduplication (full service flow)', () => {
  it('first call is new → save → replay → conflict with different payload', () => {
    const store = freshStore();
    const payload = { creator: 'GABC', amount: 500 };
    const hash = hashPayload(payload);
    const response = { statusCode: 201, body: { vaultId: 1 } };

    // First call — store not populated yet
    expect(check('GABC', 'evt-001', hash, store).kind).toBe('new');

    // Persist the successful response
    save('GABC', 'evt-001', hash, response, store);

    // Replay — same key, same payload
    const replay = check('GABC', 'evt-001', hash, store);
    expect(replay.kind).toBe('replay');
    if (replay.kind === 'replay') {
      expect(replay.cached).toEqual(response);
    }

    // Conflict — same key, different payload
    const differentHash = hashPayload({ creator: 'GABC', amount: 999 });
    expect(check('GABC', 'evt-001', differentHash, store).kind).toBe('conflict');
  });

  it('independent keys for the same user proceed without interference', () => {
    const store = freshStore();
    const h = hashPayload({ creator: 'G1', amount: 100 });

    save('G1', 'evt-A', h, { statusCode: 201, body: { vaultId: 10 } }, store);

    // evt-B is a brand-new key → 'new'
    expect(check('G1', 'evt-B', h, store).kind).toBe('new');
  });

  it('validates key format before any store operations', () => {
    expect(validateKey('valid-key-123')).toBeNull();
    expect(validateKey('bad key!')).not.toBeNull();
    expect(validateKey(undefined)).not.toBeNull();
    expect(validateKey('a'.repeat(256))).not.toBeNull();
  });
});
