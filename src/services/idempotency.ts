import { createHash } from 'crypto';

/** 1–255 ASCII alphanumeric, hyphens, underscores */
const KEY_PATTERN = /^[\w-]{1,255}$/;

/** Records live for 24 hours */
export const TTL_MS = 24 * 60 * 60 * 1000;

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

export interface CachedResponse {
  statusCode: number;
  body: unknown;
}

export interface IdempotencyRecord {
  payloadHash: string;
  response: CachedResponse;
  createdAt: number;
}

export type IdempotencyStore = Map<string, IdempotencyRecord>;

export type IdempotencyOutcome =
  | { kind: 'new' }
  | { kind: 'replay'; cached: CachedResponse }
  | { kind: 'conflict' };

// ---------------------------------------------------------------------------
// Module-level default store (injected in tests via optional parameter)
// ---------------------------------------------------------------------------

const _store: IdempotencyStore = new Map();

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/**
 * Validates the Idempotency-Key header value.
 * Returns null when valid, an error string otherwise.
 */
export function validateKey(key: string | undefined): string | null {
  if (!key || key.trim() === '') {
    return 'Missing Idempotency-Key header';
  }
  if (!KEY_PATTERN.test(key)) {
    return (
      'Idempotency-Key must be 1–255 characters and contain only ' +
      'letters, digits, hyphens, or underscores'
    );
  }
  return null;
}

/**
 * Returns a deterministic SHA-256 hex digest of `payload`.
 * Object keys are sorted recursively so key-insertion order never affects the hash.
 */
export function hashPayload(payload: unknown): string {
  const stable = JSON.stringify(payload, _sortedReplacer);
  return createHash('sha256').update(stable).digest('hex');
}

/**
 * Looks up `key` scoped to `namespace` (typically the caller's on-chain address)
 * and returns whether this is a new request, an idempotent replay, or a conflict.
 *
 * Namespacing prevents cross-user key leakage: two users sharing the same
 * Idempotency-Key value never collide in the store.
 */
export function check(
  namespace: string,
  key: string,
  payloadHash: string,
  store: IdempotencyStore = _store,
): IdempotencyOutcome {
  _evict(store);
  const record = store.get(_scopedKey(namespace, key));
  if (!record) return { kind: 'new' };
  if (record.payloadHash === payloadHash) return { kind: 'replay', cached: record.response };
  return { kind: 'conflict' };
}

/**
 * Persists a successful response so future replays return the same result.
 * Only call this after a 2xx response — never cache transient errors.
 */
export function save(
  namespace: string,
  key: string,
  payloadHash: string,
  response: CachedResponse,
  store: IdempotencyStore = _store,
): void {
  store.set(_scopedKey(namespace, key), {
    payloadHash,
    response,
    createdAt: Date.now(),
  });
}

/** Empties the provided store. Intended for test teardown only. */
export function clearAll(store: IdempotencyStore = _store): void {
  store.clear();
}

// ---------------------------------------------------------------------------
// Private helpers
// ---------------------------------------------------------------------------

function _scopedKey(namespace: string, key: string): string {
  // Null-byte separator cannot appear in either segment, so it is unambiguous.
  return `${namespace}\0${key}`;
}

function _evict(store: IdempotencyStore): void {
  const cutoff = Date.now() - TTL_MS;
  for (const [k, v] of store.entries()) {
    if (v.createdAt < cutoff) store.delete(k);
  }
}

function _sortedReplacer(_key: string, value: unknown): unknown {
  if (value !== null && typeof value === 'object' && !Array.isArray(value)) {
    const sorted: Record<string, unknown> = {};
    for (const k of Object.keys(value as object).sort()) {
      sorted[k] = (value as Record<string, unknown>)[k];
    }
    return sorted;
  }
  return value;
}
