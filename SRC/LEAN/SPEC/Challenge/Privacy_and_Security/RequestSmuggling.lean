import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.RequestSmuggling

namespace LeanNginxProofs

/-- Each request on a connection is read exactly as sent, and its body ends exactly where the HTTP rules say (its Content-Length or its chunked encoding), so no request can be hidden inside another one's body. Requests with conflicting or unclear framing, such as both Content-Length and Transfer-Encoding or two different lengths, are refused and the connection is closed. -/
theorem each_request_ends_exactly_where_its_framing_says : LeanNginxSpec.each_request_ends_exactly_where_its_framing_says := sorry

end LeanNginxProofs
