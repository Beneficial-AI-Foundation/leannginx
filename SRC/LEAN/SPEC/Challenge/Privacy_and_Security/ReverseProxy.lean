import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.ReverseProxy

namespace LeanNginxProofs

/-- When a request is passed to another server with proxy_pass, that server gets the path that was checked here, re-encoded so that it cannot be read as a different path ('..' in any spelling, backslashes, line breaks or spaces); when proxy_pass has a path, the request cannot climb out of it. A forwarded address is never longer than this server itself accepts (8192 bytes): a longer one is refused with error 414. -/
theorem forwarded_paths_cannot_be_bent : LeanNginxSpec.forwarded_paths_cannot_be_bent := sorry

/-- A request passed to another server carries exactly one Host (the host proxy_pass names, or a valid value set with proxy_set_header), exactly one correct Content-Length when it has a body, no connection-specific header of the client's, none it names in Connection (the proxy sends its own Connection: close) and one line per header. proxy_set_header removes or replaces exactly the headers it names, so 'proxy_set_header Authorization ""' keeps the client's password from the other server. The other server's answer is passed back only if its length is unambiguous; otherwise the client gets error 502. -/
theorem forwarded_headers_are_unambiguous : LeanNginxSpec.forwarded_headers_are_unambiguous := sorry

end LeanNginxProofs
