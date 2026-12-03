# Spec dependencies

Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (see `dependencies.json`).
A spec is PRIMARY when no other spec's proof uses it, SECONDARY when one does.

33 specs: 33 PRIMARY, 0 SECONDARY.

| Spec | Class | Uses | Used by |
|---|---|---|---|
| `R1_request_head` | PRIMARY | – | – |
| `R2_request_values_inert` | PRIMARY | – | – |
| `R3_path_normalisation` | PRIMARY | – | – |
| `R4_location_order` | PRIMARY | – | – |
| `R5_exact_location_wins` | PRIMARY | – | – |
| `R6_regex_exact` | PRIMARY | – | – |
| `R7_no_traversal` | PRIMARY | – | – |
| `R8_outside_irrelevant` | PRIMARY | – | – |
| `R9_root_serves_named_file` | PRIMARY | – | – |
| `R10_alias_replaces_prefix` | PRIMARY | – | – |
| `R11_listing_only_if_enabled` | PRIMARY | – | – |
| `R12_try_files_uri` | PRIMARY | – | – |
| `R13_internal_redirects` | PRIMARY | – | – |
| `R14_file_authorized` | PRIMARY | – | – |
| `R15_content_authorized` | PRIMARY | – | – |
| `R16_basic_auth` | PRIMARY | – | – |
| `R17_proxy_target` | PRIMARY | – | – |
| `R18_no_response_splitting` | PRIMARY | – | – |
| `R19_response_framing` | PRIMARY | – | – |
| `R20_ranges_in_file` | PRIMARY | – | – |
| `R21_not_modified` | PRIMARY | – | – |
| `R22_gzip` | PRIMARY | – | – |
| `R23_listing_inert` | PRIMARY | – | – |
| `R24_server_choice` | PRIMARY | – | – |
| `R25_server_name_from_config` | PRIMARY | – | – |
| `R26_rfc_musts` | PRIMARY | – | – |
| `R27_config_faithful` | PRIMARY | – | – |
| `R28_closed_world` | PRIMARY | – | – |
| `R29_end_to_end` | PRIMARY | – | – |
| `R30_framing` | PRIMARY | – | – |
| `R31_proxy_heads` | PRIMARY | – | – |
| `R32_errors_and_logs` | PRIMARY | – | – |
| `R33_redirects` | PRIMARY | – | – |
