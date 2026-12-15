import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ReverseProxy

namespace LeanNginxProofs

/-- The proxy speaks HTTP/1.1 to the other server and passes the client's headers on unchanged and in order, Authorization and conditional headers included, except connection-specific ones, those proxy_set_header names, Via (it adds its own entry) and Max-Forwards on OPTIONS (it lowers it); the other server's headers come back unchanged and in order, except connection-specific ones and those the proxy writes itself. A proxy_pass that points back at the server itself is refused by 'nginx -t' when it names one of the server's own listen addresses, and a loop through other names stops at its second pass with '508 Loop Detected', unless another proxy in the loop removes the Via header. -/
theorem the_proxy_passes_headers_on_unchanged_and_does_not_loop : LeanNginxSpec.the_proxy_passes_headers_on_unchanged_and_does_not_loop := sorry

end LeanNginxProofs
