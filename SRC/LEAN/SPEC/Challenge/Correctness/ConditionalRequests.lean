import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ConditionalRequests

namespace LeanNginxProofs

/-- For files, the conditional headers (If-Match, If-Unmodified-Since, If-None-Match, If-Modified- Since, If-Range) are evaluated exactly in the order RFC 9110 gives, so '304 Not Modified' is sent only when the client's copy matches: its entity tag (equal size and modification second; times before 1970 count as 1970) or, without If-None-Match, a date not earlier than the file's modification time. A file that changed but kept its size and second, or whose new modification time is not later than the client's date, therefore also gets 304. Dates are written in the standard HTTP format and read in all three, and a file changed in the current second gets only a weak tag. Answers relayed from another server are passed on without evaluating these headers. -/
theorem conditional_requests_follow_rfc_9110 : LeanNginxSpec.conditional_requests_follow_rfc_9110 := sorry

end LeanNginxProofs
