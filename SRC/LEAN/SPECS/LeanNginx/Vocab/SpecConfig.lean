import LeanNginx.Bytes
/-!
# Vocabulary of `LeanNginx.SpecConfig`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecConfig.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
set_option linter.unusedSimpArgs false
open LeanNginx

/-- Access-control and header-rewriting directives of stock nginx that leannginx does not
implement. Accepting any of them silently would leave a hole the operator believes is closed. -/
def securityNames : List Bytes :=
  [b!"satisfy", b!"limit_except", b!"internal", b!"if", b!"rewrite",
   b!"set", b!"ssl_verify_client", b!"ssl_client_certificate", b!"ssl_verify_depth", b!"ssl_crl",
   b!"proxy_hide_header", b!"proxy_pass_header", b!"proxy_ssl_verify",
   b!"auth_request", b!"auth_jwt", b!"limit_rate",
   b!"valid_referers", b!"secure_link", b!"set_real_ip_from", b!"real_ip_header", b!"add_trailer",
   b!"more_set_headers", b!"more_clear_headers", b!"user", b!"include", b!"map", b!"geo", b!"upstream", b!"disable_symlinks"]

end LeanNginx.Spec
