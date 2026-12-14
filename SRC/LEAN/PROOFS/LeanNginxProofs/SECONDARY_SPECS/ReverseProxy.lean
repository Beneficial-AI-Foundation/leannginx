import LeanNginxSpec.SECONDARY_SPECS.ReverseProxy
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: ReverseProxy

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R17_proxy_target : LeanNginxSpec.R17_proxy_target :=
  LeanNginx.Requirements.R17_proxy_target

theorem R31_proxy_heads : LeanNginxSpec.R31_proxy_heads :=
  LeanNginx.Requirements.R31_proxy_heads

theorem R35_proxy_manners : LeanNginxSpec.R35_proxy_manners :=
  LeanNginx.Requirements.R35_proxy_manners

theorem R36_proxy_set_header : LeanNginxSpec.R36_proxy_set_header :=
  LeanNginx.Requirements.R36_proxy_set_header

theorem R40d_proxy_fields : LeanNginxSpec.R40d_proxy_fields :=
  LeanNginx.Requirements.R40d_proxy_fields

theorem R42c_proxy_relay : LeanNginxSpec.R42c_proxy_relay :=
  LeanNginx.Requirements.R42c_proxy_relay

theorem R45_proxy_exchange : LeanNginxSpec.R45_proxy_exchange :=
  LeanNginx.Requirements.R45_proxy_exchange

theorem R48_proxy_http11 : LeanNginxSpec.R48_proxy_http11 :=
  LeanNginx.Requirements.R48_proxy_http11

theorem R53_proxy_uri_confined : LeanNginxSpec.R53_proxy_uri_confined :=
  LeanNginx.Requirements.R53_proxy_uri_confined

theorem R62_proxy_conditionals_and_classes : LeanNginxSpec.R62_proxy_conditionals_and_classes :=
  LeanNginx.Requirements.R62_proxy_conditionals_and_classes

theorem R74_proxy_target_len : LeanNginxSpec.R74_proxy_target_len :=
  LeanNginx.Requirements.R74_proxy_target_len

theorem R75_upstream_host : LeanNginxSpec.R75_upstream_host :=
  LeanNginx.Requirements.R75_upstream_host

end LeanNginxProofs
