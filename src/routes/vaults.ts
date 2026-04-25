import { Router, Request, Response } from 'express';
import {
  validateKey,
  hashPayload,
  check,
  save,
  type IdempotencyStore,
} from '../services/idempotency';

export interface CreateVaultBody {
  creator: string;
  amount: number;
  startTimestamp: number;
  endTimestamp: number;
  milestoneHash: string;
  successDestination: string;
  failureDestination: string;
  verifier?: string;
}

/**
 * Factory function that creates the vault router with an optional injected store.
 * Pass a fresh Map in tests to isolate state between test cases.
 */
export function createVaultsRouter(store?: IdempotencyStore): Router {
  const router = Router();
  let vaultCounter = 1;

  router.post('/', (req: Request, res: Response) => {
    const rawKey = req.headers['idempotency-key'] as string | undefined;

    // 1. Validate Idempotency-Key header format
    const keyError = validateKey(rawKey);
    if (keyError) {
      return res.status(400).json({ error: keyError });
    }
    const idempotencyKey = rawKey as string;

    // 2. Validate required body fields
    const body = req.body as CreateVaultBody;
    const {
      creator,
      amount,
      startTimestamp,
      endTimestamp,
      milestoneHash,
      successDestination,
      failureDestination,
      verifier,
    } = body;

    if (
      !creator ||
      amount == null ||
      !startTimestamp ||
      !endTimestamp ||
      !milestoneHash ||
      !successDestination ||
      !failureDestination
    ) {
      return res.status(400).json({ error: 'Missing required fields' });
    }

    // 3. Compute payload hash and consult the idempotency store
    const payloadHash = hashPayload(body);
    const outcome = check(creator, idempotencyKey, payloadHash, store);

    if (outcome.kind === 'replay') {
      return res.status(200).json({
        ...(outcome.cached.body as object),
        idempotency: { replayed: true },
      });
    }

    if (outcome.kind === 'conflict') {
      return res.status(409).json({
        error: 'Idempotency key already used with a different payload',
        idempotency: { conflict: true },
      });
    }

    // 4. Create the vault (stub — production code calls the Soroban contract here)
    const vaultId = vaultCounter++;
    const responseBody = {
      vaultId,
      creator,
      amount,
      startTimestamp,
      endTimestamp,
      milestoneHash,
      successDestination,
      failureDestination,
      ...(verifier ? { verifier } : {}),
      status: 'Active',
    };

    // Only persist on success to avoid caching transient errors
    save(creator, idempotencyKey, payloadHash, { statusCode: 201, body: responseBody }, store);

    return res.status(201).json({
      ...responseBody,
      idempotency: { replayed: false },
    });
  });

  return router;
}

export default createVaultsRouter();
