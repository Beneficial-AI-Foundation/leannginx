import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.VirtualHosts

namespace LeanNginxProofs

/-- The server block that answers is chosen by nginx's rules (the first exact name, then the longest matching wildcard name, then the default server), only among the servers listening on the address and port the connection came in on. On HTTPS, if the server whose certificate was sent is not the one the request names, the answer is '421 Misdirected Request'. -/
theorem the_server_block_is_chosen_as_nginx_does : LeanNginxSpec.the_server_block_is_chosen_as_nginx_does := sorry

end LeanNginxProofs
