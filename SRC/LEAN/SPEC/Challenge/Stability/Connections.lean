import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Connections

namespace LeanNginxProofs

/-- The server's connection code, run over a model in which the network, the disk and the clock may do anything (data in any pieces, timeouts, failures, files that change), answers the requests of a connection one at a time and in order, exactly as the proved functions decide, and closes the connection exactly once, at the end: a file answer sends the decided file's bytes, a listing lists the decided folder and a proxied request goes to the decided upstream and target. A '100 Continue' is sent before the server waits for the request body. That the operating system's network, file and clock calls behave like the model is assumed. -/
theorem connections_follow_the_proved_decisions : LeanNginxSpec.connections_follow_the_proved_decisions := sorry

/-- An answer relayed from another server is passed on as the proved relay decides: a body cut short is never presented as complete, and the client connection stays open only if the answer said where its body ends and it ended there, so leftover bytes are never read as the next answer. Each forwarded request is sent once and never retried. This is proved over a model of the network; that the real network calls behave like it is assumed. -/
theorem a_relayed_answer_cannot_confuse_the_client_connection : LeanNginxSpec.a_relayed_answer_cannot_confuse_the_client_connection := sorry

/-- A request whose first line is unusable (such as the old 'GET /path' form without a version, a malformed method or an unknown version) is refused as soon as that line has arrived, with the answer the whole request would get, instead of after the header timeout. In a location that serves files, a method other than GET or HEAD is answered 405 if it is one of the standard HTTP methods and 501 otherwise. -/
theorem unusable_request_lines_are_refused_at_once : LeanNginxSpec.unusable_request_lines_are_refused_at_once := sorry

end LeanNginxProofs
