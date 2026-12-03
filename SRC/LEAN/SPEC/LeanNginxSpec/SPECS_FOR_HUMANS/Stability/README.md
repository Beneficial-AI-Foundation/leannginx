# Stability

What the proofs guarantee about limits: reads, memory and work that stay bounded.

## Proved here

| File | Specs |
|---|---|
| `Bounds.lean` | R20 (a file response never reads outside the file) |

Other bounds are parts of specs filed elsewhere, because they are conjuncts of one statement:
- every compiled regex has at most 10,000 nodes (R6, `Correctness/Locations.lean`);
- passwords over 511 bytes are refused before hashing, and the hashing buffer for shorter ones is
  at most 511 × 511 bytes (R16, `Security/AccessControl.lean`);
- internal redirects and `error_page` stop after 10 hops with a 500 (R29);
- a request head over the limit is refused with 431, a body over `client_max_body_size` with 413
  (R30);
- gzip is used only for files of at most `gzipMaxSize` bytes (R22).

## Not proved (open obligations)

- **No crash, no out-of-memory:** not proved. The IO shell (`CODE/Main.lean`) is not verified, the
  Lean runtime can panic or abort on allocation failure, and memory use per connection is bounded
  only by the configured limits, without a proof. Reason: the shell and the runtime are outside
  the model.
- **Work per request:** there is no proved bound on the work to match a whole URI against a regex
  (one matching step is at most quadratic in the regex size; finitely many derivatives is argued
  in `Regex.lean`, not proved), nor on the work of a whole request.
- **Timeouts** (read deadlines, `send_timeout`, proxy connect and read timeouts) are enforced by
  the shell and are not proved.
