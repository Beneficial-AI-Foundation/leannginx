import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Stability.ResourceLimits

namespace LeanNginxProofs

/-- For each connection the server holds at most 32 KiB of a request head (plus one read) and a request body of at most client_max_body_size (64 MiB when it is set to 0), and every wait has a deadline: 60 seconds for a request head (keepalive_timeout between requests), for each read of a body, for each write and for each read from a proxied server. That a timer really enforces these deadlines, and that worker_connections caps the number of connections, is assumed, not proved. -/
theorem each_connection_uses_bounded_memory_and_time : LeanNginxSpec.each_connection_uses_bounded_memory_and_time := sorry

/-- In any time window, limit_req lets a client address through no more often than the configured rate allows, plus the burst and one, whatever other clients do, also when its table is full (the least recently used entry is then set aside without resetting anyone's allowance), and the delay it imposes is waited exactly. This is proved for the server's limiter code over a model of the clock and of waiting; that the shared limiter is updated under one lock and that a wait lasts the time asked is assumed. -/
theorem limit_req_holds_each_client_to_its_rate : LeanNginxSpec.limit_req_holds_each_client_to_its_rate := sorry

/-- limit_conn counts, for each client address, exactly the requests that took a place and have not finished, and never lets the count exceed the configured number: a request that finds the count at the limit is refused. A request gives its place back when it ends, also when it fails or is cut off. This is proved for the server's request code over a model of the network, the disk and the clock. -/
theorem limit_conn_caps_the_requests_in_progress : LeanNginxSpec.limit_conn_caps_the_requests_in_progress := sorry

/-- Rate and connection limits are checked before allow/deny rules and passwords, at most once each per request, and a request they refuse is refused whatever its credentials. Each limit zone keeps a fixed number of entries set by its configured size, so no client can make the server keep more. -/
theorem limits_come_first_and_their_memory_is_fixed : LeanNginxSpec.limits_come_first_and_their_memory_is_fixed := sorry

end LeanNginxProofs
