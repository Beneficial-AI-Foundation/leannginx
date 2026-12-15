# Spec dependencies

Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (see `dependencies.json`).
A spec is PRIMARY when `specs.csv` lists it, SECONDARY otherwise. "Uses" lists the specs whose
proofs its proof uses.

117 specs: 35 PRIMARY, 82 SECONDARY.

SECONDARY specs no PRIMARY spec uses: `R22_gzip`.

| Spec | Class | Uses | Used by |
|---|---|---|---|
| `a_relayed_answer_cannot_confuse_the_client_connection` | PRIMARY | `R42c_proxy_relay`, `R45_proxy_exchange`, `R48_proxy_http11` | – |
| `allow_and_deny_check_the_connection_address` | PRIMARY | `R39_access`, `R42d_shell_inputs` | – |
| `certificates_come_only_from_the_connections_address` | PRIMARY | `R76_cert_local_address` | – |
| `conditional_requests_follow_rfc_9110` | PRIMARY | `R21_not_modified`, `R37_preconditions`, `R47_rfc_musts`, `R49_dates_and_tags`, `R71_rfc_round3` | – |
| `connections_follow_the_proved_decisions` | PRIMARY | `R43_whole_connection`, `R44_file_bytes`, `R45_proxy_exchange`, `R63_continue_first`, `R77_dispatch` | – |
| `each_connection_uses_bounded_memory_and_time` | PRIMARY | `R42b_resource_bounds` | – |
| `each_request_ends_exactly_where_its_framing_says` | PRIMARY | `R1_request_head`, `R30_framing`, `R34_chunked_requests`, `R42a_connection_loop` | – |
| `error_pages_keep_their_headers_and_log_lines_cannot_be_forged` | PRIMARY | `R32_errors_and_logs` | – |
| `every_401_asks_for_a_password` | PRIMARY | `R72_no_bare_401` | – |
| `every_response_says_where_it_ends` | PRIMARY | `R19_response_framing`, `R26_rfc_musts`, `R40c_generated_heads`, `R51_nginx_compat` | – |
| `files_outside_the_folder_cannot_change_the_answer` | PRIMARY | `R8_outside_irrelevant` | – |
| `folder_listings_only_when_enabled_and_inert` | PRIMARY | `R11_listing_only_if_enabled`, `R23_listing_inert` | – |
| `forwarded_headers_are_unambiguous` | PRIMARY | `R31_proxy_heads`, `R36_proxy_set_header`, `R75_upstream_host` | – |
| `forwarded_paths_cannot_be_bent` | PRIMARY | `R17_proxy_target`, `R53_proxy_uri_confined`, `R74_proxy_target_len` | – |
| `gzip_is_used_only_when_allowed` | PRIMARY | `R22_gzip_choice` | – |
| `https_carries_only_encrypted_http_and_ends_cleanly` | PRIMARY | `R64_tls_records`, `R73_tls_wire` | – |
| `limit_conn_caps_the_requests_in_progress` | PRIMARY | `R56_limit_conn`, `R67_limiter_io` | – |
| `limit_req_holds_each_client_to_its_rate` | PRIMARY | `R55_limit_req`, `R67_limiter_io`, `R69_limit_req_evicts` | – |
| `limits_come_first_and_their_memory_is_fixed` | PRIMARY | `R57_limit_order_memory` | – |
| `nginx_t_refuses_what_the_server_would_not_enforce` | PRIMARY | `R28_closed_world`, `R52_refused_forms`, `R54_no_silent_knobs`, `R59_unsupported_refused` | – |
| `nothing_can_add_lines_to_a_header` | PRIMARY | `R18_no_response_splitting`, `R2_request_values_inert`, `R70_field_grammar` | – |
| `passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user` | PRIMARY | `R16_basic_auth`, `R60_auth_cost` | – |
| `protected_content_needs_the_password` | PRIMARY | `R14_file_authorized`, `R29_end_to_end` | – |
| `ranges_send_exactly_the_requested_bytes` | PRIMARY | `R20_ranges_in_file`, `R44_file_bytes`, `R50_ranges_multipart` | – |
| `redirects_stay_on_this_site_unless_configured` | PRIMARY | `R25_server_name_from_config`, `R33_redirects` | – |
| `regex_locations_cannot_quietly_skip_a_protected_prefix` | PRIMARY | `R15_content_authorized` | – |
| `regex_locations_match_without_backtracking` | PRIMARY | `R68_regex_captures`, `R6_regex_exact` | – |
| `requests_are_read_as_http_1_1_says` | PRIMARY | `R40a_request_targets`, `R40b_received_fields`, `R61_ignored_fields` | – |
| `root_alias_try_files_and_index_serve_the_named_file` | PRIMARY | `R10_alias_replaces_prefix`, `R12_try_files_uri`, `R58_absolute_index`, `R9_root_serves_named_file` | – |
| `served_files_stay_inside_the_location_folder` | PRIMARY | `R13_internal_redirects`, `R3_path_normalisation`, `R7_no_traversal` | – |
| `the_configuration_means_what_its_text_says` | PRIMARY | `R27_config_faithful`, `R46_config_paths` | – |
| `the_location_is_chosen_as_nginx_documents` | PRIMARY | `R4_location_order`, `R5_exact_location_wins` | – |
| `the_proxy_passes_headers_on_unchanged_and_does_not_loop` | PRIMARY | `R35_proxy_manners`, `R40d_proxy_fields`, `R62_proxy_conditionals_and_classes` | – |
| `the_server_block_is_chosen_as_nginx_does` | PRIMARY | `R24_server_choice`, `R38_misdirected_and_small` | – |
| `unusable_request_lines_are_refused_at_once` | PRIMARY | `R41_request_line_and_method` | – |
| `R1_request_head` | SECONDARY | – | `each_request_ends_exactly_where_its_framing_says` |
| `R2_request_values_inert` | SECONDARY | – | `nothing_can_add_lines_to_a_header` |
| `R3_path_normalisation` | SECONDARY | – | `served_files_stay_inside_the_location_folder` |
| `R4_location_order` | SECONDARY | – | `the_location_is_chosen_as_nginx_documents` |
| `R5_exact_location_wins` | SECONDARY | – | `the_location_is_chosen_as_nginx_documents` |
| `R6_regex_exact` | SECONDARY | – | `regex_locations_match_without_backtracking` |
| `R7_no_traversal` | SECONDARY | – | `served_files_stay_inside_the_location_folder` |
| `R8_outside_irrelevant` | SECONDARY | – | `files_outside_the_folder_cannot_change_the_answer` |
| `R9_root_serves_named_file` | SECONDARY | – | `root_alias_try_files_and_index_serve_the_named_file` |
| `R10_alias_replaces_prefix` | SECONDARY | – | `root_alias_try_files_and_index_serve_the_named_file` |
| `R11_listing_only_if_enabled` | SECONDARY | – | `folder_listings_only_when_enabled_and_inert` |
| `R12_try_files_uri` | SECONDARY | – | `root_alias_try_files_and_index_serve_the_named_file` |
| `R13_internal_redirects` | SECONDARY | – | `served_files_stay_inside_the_location_folder` |
| `R14_file_authorized` | SECONDARY | – | `protected_content_needs_the_password` |
| `R15_content_authorized` | SECONDARY | – | `regex_locations_cannot_quietly_skip_a_protected_prefix` |
| `R16_basic_auth` | SECONDARY | – | `passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user` |
| `R17_proxy_target` | SECONDARY | – | `forwarded_paths_cannot_be_bent` |
| `R18_no_response_splitting` | SECONDARY | – | `nothing_can_add_lines_to_a_header` |
| `R19_response_framing` | SECONDARY | – | `every_response_says_where_it_ends` |
| `R20_ranges_in_file` | SECONDARY | – | `ranges_send_exactly_the_requested_bytes` |
| `R21_not_modified` | SECONDARY | – | `conditional_requests_follow_rfc_9110` |
| `R22_gzip` | SECONDARY | – | – |
| `R22_gzip_choice` | SECONDARY | – | `gzip_is_used_only_when_allowed` |
| `R23_listing_inert` | SECONDARY | – | `folder_listings_only_when_enabled_and_inert` |
| `R24_server_choice` | SECONDARY | – | `the_server_block_is_chosen_as_nginx_does` |
| `R25_server_name_from_config` | SECONDARY | – | `redirects_stay_on_this_site_unless_configured` |
| `R26_rfc_musts` | SECONDARY | – | `every_response_says_where_it_ends` |
| `R27_config_faithful` | SECONDARY | – | `the_configuration_means_what_its_text_says` |
| `R28_closed_world` | SECONDARY | – | `nginx_t_refuses_what_the_server_would_not_enforce` |
| `R29_end_to_end` | SECONDARY | – | `protected_content_needs_the_password` |
| `R30_framing` | SECONDARY | – | `each_request_ends_exactly_where_its_framing_says` |
| `R31_proxy_heads` | SECONDARY | – | `forwarded_headers_are_unambiguous` |
| `R32_errors_and_logs` | SECONDARY | – | `error_pages_keep_their_headers_and_log_lines_cannot_be_forged` |
| `R33_redirects` | SECONDARY | – | `redirects_stay_on_this_site_unless_configured` |
| `R34_chunked_requests` | SECONDARY | – | `each_request_ends_exactly_where_its_framing_says` |
| `R35_proxy_manners` | SECONDARY | – | `the_proxy_passes_headers_on_unchanged_and_does_not_loop` |
| `R36_proxy_set_header` | SECONDARY | – | `forwarded_headers_are_unambiguous` |
| `R37_preconditions` | SECONDARY | – | `conditional_requests_follow_rfc_9110` |
| `R38_misdirected_and_small` | SECONDARY | – | `the_server_block_is_chosen_as_nginx_does` |
| `R39_access` | SECONDARY | – | `allow_and_deny_check_the_connection_address` |
| `R40a_request_targets` | SECONDARY | – | `requests_are_read_as_http_1_1_says` |
| `R40b_received_fields` | SECONDARY | – | `requests_are_read_as_http_1_1_says` |
| `R40c_generated_heads` | SECONDARY | – | `every_response_says_where_it_ends` |
| `R40d_proxy_fields` | SECONDARY | – | `the_proxy_passes_headers_on_unchanged_and_does_not_loop` |
| `R41_request_line_and_method` | SECONDARY | – | `unusable_request_lines_are_refused_at_once` |
| `R42a_connection_loop` | SECONDARY | – | `each_request_ends_exactly_where_its_framing_says` |
| `R42b_resource_bounds` | SECONDARY | – | `each_connection_uses_bounded_memory_and_time` |
| `R42c_proxy_relay` | SECONDARY | – | `a_relayed_answer_cannot_confuse_the_client_connection` |
| `R42d_shell_inputs` | SECONDARY | – | `allow_and_deny_check_the_connection_address` |
| `R43_whole_connection` | SECONDARY | – | `connections_follow_the_proved_decisions` |
| `R44_file_bytes` | SECONDARY | – | `connections_follow_the_proved_decisions`, `ranges_send_exactly_the_requested_bytes` |
| `R45_proxy_exchange` | SECONDARY | – | `a_relayed_answer_cannot_confuse_the_client_connection`, `connections_follow_the_proved_decisions` |
| `R46_config_paths` | SECONDARY | – | `the_configuration_means_what_its_text_says` |
| `R47_rfc_musts` | SECONDARY | – | `conditional_requests_follow_rfc_9110` |
| `R48_proxy_http11` | SECONDARY | – | `a_relayed_answer_cannot_confuse_the_client_connection` |
| `R49_dates_and_tags` | SECONDARY | – | `conditional_requests_follow_rfc_9110` |
| `R50_ranges_multipart` | SECONDARY | – | `ranges_send_exactly_the_requested_bytes` |
| `R51_nginx_compat` | SECONDARY | – | `every_response_says_where_it_ends` |
| `R52_refused_forms` | SECONDARY | – | `nginx_t_refuses_what_the_server_would_not_enforce` |
| `R53_proxy_uri_confined` | SECONDARY | – | `forwarded_paths_cannot_be_bent` |
| `R54_no_silent_knobs` | SECONDARY | – | `nginx_t_refuses_what_the_server_would_not_enforce` |
| `R55_limit_req` | SECONDARY | – | `limit_req_holds_each_client_to_its_rate` |
| `R56_limit_conn` | SECONDARY | – | `limit_conn_caps_the_requests_in_progress` |
| `R57_limit_order_memory` | SECONDARY | – | `limits_come_first_and_their_memory_is_fixed` |
| `R58_absolute_index` | SECONDARY | – | `root_alias_try_files_and_index_serve_the_named_file` |
| `R59_unsupported_refused` | SECONDARY | – | `nginx_t_refuses_what_the_server_would_not_enforce` |
| `R60_auth_cost` | SECONDARY | – | `passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user` |
| `R61_ignored_fields` | SECONDARY | – | `requests_are_read_as_http_1_1_says` |
| `R62_proxy_conditionals_and_classes` | SECONDARY | – | `the_proxy_passes_headers_on_unchanged_and_does_not_loop` |
| `R63_continue_first` | SECONDARY | – | `connections_follow_the_proved_decisions` |
| `R64_tls_records` | SECONDARY | – | `https_carries_only_encrypted_http_and_ends_cleanly` |
| `R67_limiter_io` | SECONDARY | – | `limit_conn_caps_the_requests_in_progress`, `limit_req_holds_each_client_to_its_rate` |
| `R68_regex_captures` | SECONDARY | – | `regex_locations_match_without_backtracking` |
| `R69_limit_req_evicts` | SECONDARY | – | `limit_req_holds_each_client_to_its_rate` |
| `R70_field_grammar` | SECONDARY | – | `nothing_can_add_lines_to_a_header` |
| `R71_rfc_round3` | SECONDARY | – | `conditional_requests_follow_rfc_9110` |
| `R72_no_bare_401` | SECONDARY | – | `every_401_asks_for_a_password` |
| `R73_tls_wire` | SECONDARY | – | `https_carries_only_encrypted_http_and_ends_cleanly` |
| `R74_proxy_target_len` | SECONDARY | – | `forwarded_paths_cannot_be_bent` |
| `R75_upstream_host` | SECONDARY | – | `forwarded_headers_are_unambiguous` |
| `R76_cert_local_address` | SECONDARY | – | `certificates_come_only_from_the_connections_address` |
| `R77_dispatch` | SECONDARY | – | `connections_follow_the_proved_decisions` |
