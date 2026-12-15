import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.HTTPS

namespace LeanNginxProofs

/-- On an HTTPS port, once the TLS handshake has succeeded, everything the server sends goes inside TLS records: the HTTP bytes as encrypted application data, complete and in order, with no other records but TLS's own key updates, and when LeanTLS's reads and writes on the connection succeed, the connection ends with a TLS close_notify alert while it stays within TLS's usage limits (a client that sends a record that does not decrypt gets TLS's bad_record_mac alert instead). A client that speaks plain HTTP to an HTTPS port gets nginx's plaintext 400 answer. This is proved over LeanTLS's own model of a connection; that LeanTLS's network code behaves as that model, and the encryption itself, rest on LeanTLS. -/
theorem https_carries_only_encrypted_http_and_ends_cleanly : LeanNginxSpec.https_carries_only_encrypted_http_and_ends_cleanly := sorry

/-- A certificate is only ever chosen from a server whose listen matches the address and port the connection was accepted on: the certificate of a server with 'listen 127.0.0.1:443 ssl' is never sent on a connection to another address, whatever name the client asks for (SNI). Among those servers the one the SNI name selects (or the default server) gives its own certificate, and where every listen on the port is for every address the choice is the same as without this rule. This assumes the operating system reports the connection's local address correctly. -/
theorem certificates_come_only_from_the_connections_address : LeanNginxSpec.certificates_come_only_from_the_connections_address := sorry

end LeanNginxProofs
