import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.Configuration

namespace LeanNginxProofs

/-- If 'nginx -t' accepts a configuration, every directive in it is implemented and allowed where it stands, or is on a fixed list of settings that have no effect here, each of which gets a warning except process and buffer settings. nginx's access-control and rewriting directives that leannginx does not implement (such as satisfy, if, rewrite and limit_except), named and nested locations, regex server names and 'error_page … =code' are refused, never silently ignored. -/
theorem nginx_t_refuses_what_the_server_would_not_enforce : LeanNginxSpec.nginx_t_refuses_what_the_server_would_not_enforce := sorry

end LeanNginxProofs
