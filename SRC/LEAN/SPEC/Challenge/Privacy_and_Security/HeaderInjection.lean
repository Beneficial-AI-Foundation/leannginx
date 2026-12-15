import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.HeaderInjection

namespace LeanNginxProofs

/-- Nothing a client sends, no file name and no configuration text can add a header line or end a header block early: header values the server reads contain no line breaks, and every header block it writes, to clients and to other servers, has exactly one line per header, each following the HTTP grammar. -/
theorem nothing_can_add_lines_to_a_header : LeanNginxSpec.nothing_can_add_lines_to_a_header := sorry

/-- When error_page replaces an error's page, the answer keeps the headers that error needs: the login prompt of a 401 from a password check and the list of allowed methods of a 405. Every request byte written to the access log is escaped to printable text, so a request always makes exactly one log line and cannot forge others. -/
theorem error_pages_keep_their_headers_and_log_lines_cannot_be_forged : LeanNginxSpec.error_pages_keep_their_headers_and_log_lines_cannot_be_forged := sorry

end LeanNginxProofs
