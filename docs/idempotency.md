# Idempotency Contract — POST /api/vaults

## Overview

The vault creation endpoint (`POST /api/vaults`) supports client-controlled idempotency via the `Idempotency-Key` header. Clients may safely retry a failed or timed-out request without risking duplicate vault creation.

---

## Request header

| Header            | Required | Description                                          |
|-------------------|----------|------------------------------------------------------|
| `Idempotency-Key` | Yes      | Unique key chosen by the caller to identify the request |

### Key format rules

- **Length**: 1–255 characters  
- **Charset**: ASCII letters (`a-z`, `A-Z`), digits (`0-9`), hyphens (`-`), underscores (`_`)  
- Recommendation: use a UUID v4 (e.g. `550e8400-e29b-41d4-a716-446655440000`)

Invalid keys are rejected immediately with `400 Bad Request`.

---

## Behavior

### 1. First request (new)

The key has never been seen before. The server processes the vault creation and caches the response.

```
HTTP 201 Created
{
  "vaultId": 42,
  "creator": "GABC...",
  "status": "Active",
  ...
  "idempotency": { "replayed": false }
}
```

### 2. Replay (same key + identical payload)

The key was used before **with the exact same payload**. The server returns the cached response without re-executing the operation.

```
HTTP 200 OK
{
  "vaultId": 42,          ← same ID as original
  "creator": "GABC...",
  "status": "Active",
  ...
  "idempotency": { "replayed": true }
}
```

### 3. Conflict (same key + different payload)

The key was used before **with a different payload**. The server refuses to process the request and returns a conflict error.

```
HTTP 409 Conflict
{
  "error": "Idempotency key already used with a different payload",
  "idempotency": { "conflict": true }
}
```

### 4. Missing or invalid key

```
HTTP 400 Bad Request
{
  "error": "Missing Idempotency-Key header"
}
```

```
HTTP 400 Bad Request
{
  "error": "Idempotency-Key must be 1–255 characters and contain only letters, digits, hyphens, or underscores"
}
```

---

## Payload hashing

Payloads are compared by a **SHA-256 hash of a canonicalized JSON representation** (object keys sorted recursively). This means:

- `{ "b": 2, "a": 1 }` and `{ "a": 1, "b": 2 }` are treated as **identical**.
- Arrays are **order-sensitive** — `[1, 2]` ≠ `[2, 1]`.

---

## Record lifetime (TTL)

Idempotency records expire after **24 hours**. Expired records are evicted lazily on the next request for the same key. After expiry:

- A previously-used key is treated as **new** again.
- Clients relying on idempotency for long-running flows should use a fresh key per operation.

---

## Security assumptions

### Cross-user namespace isolation

Each idempotency record is internally scoped to the `creator` address extracted from the request body. Two users sharing the same `Idempotency-Key` value operate in completely separate namespaces and will never interfere with each other:

```
namespace = creator address
store key = sha256_namespace + "\0" + idempotency_key
```

This ensures:
- User A's cached vault response is never served to User B.
- User A cannot poison User B's idempotency state.

### Response poisoning prevention

The server only caches **successful (`201`) responses**. Transient server errors are never stored, so a failing retry will always re-execute the operation rather than permanently returning a cached error.

### No secret data in keys

The `Idempotency-Key` is a client-chosen correlator, not a secret. It is stored in server memory alongside a hash of the request payload. Never include sensitive data (passwords, private keys) in the key.

---

## Implementation reference

| File | Purpose |
|------|---------|
| `src/services/idempotency.ts` | Core logic: key validation, payload hashing, store operations |
| `src/routes/vaults.ts` | Express router that enforces idempotency on `POST /api/vaults` |
| `src/tests/eventIdempotency.test.ts` | Unit tests for the idempotency service |
| `src/routes/vaults.test.ts` | Integration tests for the vault route |

---

## Running the tests

```bash
npm install
npm test                 # run all tests
npm run test:coverage    # run with coverage (≥ 95% required)
```
