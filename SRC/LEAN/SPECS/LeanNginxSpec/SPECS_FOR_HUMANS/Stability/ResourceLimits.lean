import LeanNginxSpec.SECONDARY_SPECS.ResourceLimits
/-!
# Stability: Memory, time and rate limits

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Stability/ResourceLimits.lean`, under the same names.

Assumptions (the same for every spec; see "Assumptions" in `README.md` and "Outside this
contract" in `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`): the proofs are about the server's Lean
code. The operating system's network, file and clock calls are assumed to do what the server's
model of them says, and LeanTLS's socket code what LeanTLS's model says. Trusted as well: the Lean
kernel, the Lean and C compilers, the Lean runtime and libuv, the C in `SRC/NATIVE/reuseport.c`,
LeanTLS (its own proofs and trusted base) and lean-zip (whose C primitives the server runs). Where
a spec rests on more than this, its text says so.
-/

namespace LeanNginxSpec

/--PRIMARY SPEC
For each connection the server holds at most 32 KiB of a request head (plus one read) and a
request body of at most client_max_body_size (64 MiB when it is set to 0), and every wait has a
deadline: 60 seconds for a request head (keepalive_timeout between requests), for each read of a
body, for each write and for each read from a proxied server. That a timer really enforces these
deadlines, and that worker_connections caps the number of connections, is assumed, not proved.
-/
def each_connection_uses_bounded_memory_and_time : Prop :=
  R42b_resource_bounds

/--PRIMARY SPEC
In any time window, limit_req lets a client address through no more often than the configured
rate allows, plus the burst and one, whatever other clients do, also when its table is full (the
least recently used entry is then set aside without resetting anyone's allowance), and the delay
it imposes is waited exactly. This is proved for the server's limiter code over a model of the
clock and of waiting; that the shared limiter is updated under one lock and that a wait lasts
the time asked is assumed.
-/
def limit_req_holds_each_client_to_its_rate : Prop :=
  R55_limit_req ∧
  R67_limiter_io ∧
  R69_limit_req_evicts

/--PRIMARY SPEC
limit_conn counts, for each client address, exactly the requests that took a place and have not
finished, and never lets the count exceed the configured number: a request that finds the count
at the limit is refused. A request gives its place back when it ends, also when it fails or is
cut off. This is proved for the server's request code over a model of the network, the disk and
the clock.
-/
def limit_conn_caps_the_requests_in_progress : Prop :=
  R56_limit_conn ∧
  R67_limiter_io

/--PRIMARY SPEC
Rate and connection limits are checked before allow/deny rules and passwords, at most once each
per request, and a request they refuse is refused whatever its credentials. Each limit zone
keeps a fixed number of entries set by its configured size, so no client can make the server
keep more.
-/
def limits_come_first_and_their_memory_is_fixed : Prop :=
  R57_limit_order_memory

end LeanNginxSpec
