import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Responses

namespace LeanNginxProofs

/-- Every response the server makes itself says where its body ends: a Content-Length equal to the bytes a GET receives (a HEAD gets the same head and no body), or no body at all for 1xx, 204 and 304 (a 205 has Content-Length: 0). A proxied server's answer keeps its own length; without one it is re-chunked for an HTTP/1.1 client and ended by closing the connection for an HTTP/1.0 client. A file is assumed not to change while it is sent. Errors the server makes itself are 4xx or 5xx codes, also after error_page, unless a 'return' line sets another code or error_page names a full URL (302). Status lines and headers follow the HTTP grammar, with nginx's reason phrases and error pages. -/
theorem every_response_says_where_it_ends : LeanNginxSpec.every_response_says_where_it_ends := sorry

/-- Every 401 answer the server makes, also after internal redirects and as an error page, carries a login prompt (WWW-Authenticate: Basic realm=…): 'nginx -t' refuses configurations that could send a 401 without one, such as 'return 401'. This assumes the rate limits do not refuse with 401, which 'nginx -t' also rules out; a 401 relayed from another server is that server's own. -/
theorem every_401_asks_for_a_password : LeanNginxSpec.every_401_asks_for_a_password := sorry

end LeanNginxProofs
