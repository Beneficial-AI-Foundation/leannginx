import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.RequestParsing

namespace LeanNginxProofs

/-- Only the request forms HTTP/1.1 allows are accepted: a path starting with '/', or a full http:// or https:// address that names a host. Header values are read without surrounding spaces and list headers element by element, request heads over 32 KiB are refused (414 or 431), and headers the server does not act on change nothing in its answer unless the configuration reads them. -/
theorem requests_are_read_as_http_1_1_says : LeanNginxSpec.requests_are_read_as_http_1_1_says := sorry

end LeanNginxProofs
