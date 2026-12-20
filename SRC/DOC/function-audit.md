# Per-function audit of the specification

This records how the specs of leannginx were checked for coverage in the second review
(30 November 2026), and the result, updated for the third review (11 December 2026). The contract
is `LeanNginx/Requirements.lean` (R1–R42); the theorems below are in `LeanNginx/Spec*.lean`
(namespace `LeanNginx.Spec`). Every theorem is pinned by the axiom audit (`./audit.sh`, 761
theorems on 2026-12-11).

## Method

Every top-level declaration of the pure layer (`LeanNginx/{Bytes, Uri, Http, Regex, Config, Route,
Response, Auth, Crypt, Serve, Proxy}.lean`, about 400 `def`s, structures and inductives) got one
label:

| Label | Meaning |
|---|---|
| **HAS** | A theorem states its behaviour for all inputs (or the security-relevant part of it), usually restated in a requirement. |
| **TRANSITIVE** | No theorem of its own, but a theorem about its caller determines everything that matters about it (a parser helper under a parser theorem, a step under a loop theorem). |
| **WORTH** | Would deserve a theorem of its own; none yet. These are the open gaps. |
| **SKIP** | Not worth a theorem, with the reason: a constant, message text, display formatting, or a definition that *is* the spec (a type, a predicate). |

`Main.lean` (the IO shell) was audited for decisions: each function is **EXTRACT** (it made a
decision about a status, header, length or path; that decision now lives in a pure, specified
function, named below) or **OK-IO** (it only moves bytes or talks to the operating system).

The labels were derived from the code as it is, not from memory: for each declaration, the
theorem statements that mention it were listed with a script
(`grep` of `^theorem … :=` statements in `Requirements.lean` and `Spec*.lean`, matching the name
as a whole word), and each hit or miss was then read by hand. A theorem that only mentions a
name in passing (for example a type in a binder) does not count as HAS.

## Bytes

| Function | Label | Theorems |
|---|---|---|
| `isToken`, `isTChar` | HAS | `parseRequest_method_token`, `parseRequest_fields` (R1), `elabSetting_headers_ok` (R28) |
| `lowerB`, `toLower` | HAS | `parseRequest_names_lower` (R1), `regex_ci_lower` (R6), `foldCase_true` |
| `decDigits`, `parseNat?` | HAS | `parseNat_decDigits_roundtrip` (R19), `parseNat_some_iff`, `parseNat_lt` |
| `hexDigitsB`, `hexVal?` | HAS | `hexDigitsB_inj`, `hexVal_lt` (ETags, `etag_injective`, R21) |
| `trimWS`, `isWS` | HAS | `trimWS_spec` |
| `splitFirst` | HAS | `splitFirst_spec` |
| `splitOnByte`, `isPrefixB` | TRANSITIVE | `parseRequest_head_lines` (R1), `selectLocation_*` (R4) |
| `isDigit`, `isAlpha`, `isUpper`, `isLowerA` | SKIP | byte-class predicates; they are the definitions the specs use |
| `joinWith`, `toStr`, `toStrStrict?`, `ofStr` | SKIP | conversions used for messages and the shell |

## Uri

| Function | Label | Theorems |
|---|---|---|
| `normalizePath`, `normalizeDecoded`, `normSegs`, `segOk` | HAS | `normalizePath_decodes_once`, `_segments_safe`, `_uri_stable`, `_uri_rooted`, `_encode_join` (R3) |
| `percentDecode`, `percentEncode` | HAS | `percentDecode_encode`, `percentEncode_safe` (R3) |
| `percentEncodeSeg` | HAS | `percentEncodeSeg_relative`, `percentEncodeSeg_roundtrip` (R23) |
| `percentEncodeStrict`, `proxySafeByte`, `proxyAmbiguous` | HAS | `route_proxy_target` (R17) |
| `encodeTargetBytes`, `targetByteOk` | HAS | `internalTarget_query_ok` (R13), `route_proxy_target_clean` (R17) |
| `splitTarget` | HAS | `splitTarget_recon` |
| `lastSegDir` | HAS | `vector_lastSegDir` (vector; behaviour fixed by `normalizePath_*`) |
| `NPath.uri`, `Safe` | SKIP | definitions used by the specs |
| `pathSafeByte`, `segSafeByte`, `hexUpper` | TRANSITIVE | `percentEncode_safe`, `percentDecode_encode` |

## Http

| Function | Label | Theorems |
|---|---|---|
| `parseRequest` | HAS | R1, R2: `parseRequest_head_lines`, `_fields`, `_names_lower`, `_singletons`, `_http11_host`, `_content_length`, `_no_content_length`, `_no_transfer_encoding`, `_chunked` (R34), `_values_no_crlf`, `_host_safe`, `_query_ok`, `_target_bound` |
| `parseVersion`, `parseTarget`, `splitAuthority`, `absoluteRest`, `parseField`, `headLines`, `parseHost` | HAS | `parseRequest_head_lines` (R1), `vector_minor_versions`, `vector_https_absolute_form`, `vector_absolute_empty_path`, `parseTarget_absolute` (R38), `parseRequest_host_field`, `parseHost_ok_vals`, `splitAuthority_snd_sub`, `absoluteRest_some`, `parseTarget_forms`, `parseRequest_target_forms` (R40a), `parseField_trimmed` (R40b) |
| `parseVersion` (exact) | HAS | `parseVersion_ok` (R41: `HTTP/1.0` and `HTTP/1.d` only) |
| `requestLineError`, `knownMethod` | HAS | `requestLineError_parseRequest`, `requestLineError_any_rest`, `parseRequest_ok_requestLine`, `vector_requestLineError`; `knownMethod_iff`, `route_method_status`, `vector_method_status` (R41) |
| `parseContentLength`, `parseHost`, `hostOk'`, `singletonsOk`, `stripCR`, `fieldByteOk`, `hasDotDot` | TRANSITIVE | the `parseRequest_*` theorems |
| `bodyFraming`, `teCodings` | HAS | `bodyFraming_refusals`, `parseRequest_chunked`, `vector_te_requests` (R1, R34) |
| `hostName`, `hostOk`, `hostByteOk` | HAS | `hostName_chars` |
| `Request.originTarget` | HAS | `parseRequest_originTarget_rooted`, `_origin` (R25) |
| `Request.keepAlive` | HAS | `keepAlive_iff`, `keepAlive_cases`; used by `keepAfter_spec` (R30); `keepAlive_ignores_empty` (R40b) |
| `Request.wants100Continue` | HAS | `wants100_only_http11` (R26) |
| `findHeadEnd`, `findHeadEndFrom`, `headEndAt` | HAS | `findHeadEnd_first`; `frame_ready` (R30) |
| `headerVals`, `header?`, `singletonFields`, `validValue`, `maxTarget` | SKIP | lookups and constants the specs are stated with |
| `parseFields` | HAS | `parseFields_trimmed`, `parseFields_ws_none` (R40b); `parseUpstreamHead_spec` |

## Regex

| Function | Label | Theorems |
|---|---|---|
| `regexMatches`, `Re.matchB`, `Re.deriv`, `Re.nullable`, `mkAlt`, `mkSeq`, `sortByKey`, … | HAS | `regexMatches_iff` (R6) against `Matches`; `regex_deriv_size` |
| `compileRegex`, `compileAlts`, `splitTopAlts` | HAS | `regex_alternation` (R6) |
| `compileAlt`, `startAnchored`, `endAnchored`, `altBody`, `dollarRe`, `dropStart`, `endsWithAnchor` | HAS | `regex_anchors`, `regex_unanchored_start`, `_end` (R6), `vector_regex_dollar` |
| `isRegexMeta`, literal path of `parseSeq`/`parseAtom` | HAS | `regex_literal`, `_ci`, `_anchored` (R6) |
| case folding in the parser | HAS | `regex_ci_lower`, `regex_ci_same` (R6) |
| `repeatRe`, `boundedRe`, `parseQuant`, `parseBraces`, `digitsPrefix` | HAS | `regex_star`, `regex_repeat`, `regex_bounded`, `regex_at_least`; `vector_regex_quantifiers` |
| `digitR`, `wordR`, `spaceR`, `posixClass`, `CClass.mem` | HAS | `regex_escape_classes`, `regex_posix_classes` (R6) |
| `escUnsupported`, `escRanges`, `parseClassBody`, `classAtom` | HAS | `regex_escape_refused_atom`, `_class`; `vector_regex_class_ranges`, `vector_regex_posix` |
| `maxReSize`, `Re.size` | HAS | `regex_size_cap` (R6) |
| `Re.derivs`, `Re.derivStates`, `Re.stateBound`, `Re.parts`, `Re.later`, `altsOver`, `wordsUpTo` | HAS | `regex_finite_states`, `derivs_mem_derivStates`, `matchB_eq_derivs`, `derivs_size`, `derivs_deriv_size` (R6; `Proofs/RegexStates.lean`) |
| `Re.maybeNonEmpty` | HAS | `maybeNonEmpty_of_matches`, `maybeNonEmpty_derivs_of_match` (used by `regexShadows_sound`, R15) |
| groups, `(?:…)`, `.` and the rest of `parseAtom` | TRANSITIVE | vectors only (`vector_regex*`); not proved against a PCRE semantics (Requirements, outside item 5) |
| `rng`, `foldRanges`, `mkCls`, `anyByte`, `escLiteral`, `ClassItem` | TRANSITIVE | the class theorems above |
| Work bound over a whole URI | HAS | `regex_finite_states` (R6): the state after any input is one of `r.derivStates`, of at most `r.stateBound` nodes (a constant of the pattern, possibly exponential in its size) |

## Regex captures (`RegexCap.lean`, R68; specs in `SpecCapture.lean`, `Proofs/RegexCap*.lean`)

| Function | Label | Theorems |
|---|---|---|
| `compileCap`, `compileCapAlt(s)`, `parseAltT`/`parseSeqT`/`parseAtomT`/`parseQuantT`, `groupKind`, `quantMode`, `boundedT`, `repeatT`, `TRe.erase`, `TRe.ofRe` | HAS | `parseT_erase`, `compileCap_spec` (erases to `compileRegex`'s regex), `capMatch_isSome_iff` (R68) |
| `capMatch`, `vmRun`, `stepEv`, `expT`, `expS`, `dedupe`, `CapProg.prog`, `CapAlt.prog`, `altsT` | HAS | `capMatch_eq_pcreFirst` against `pcreFirst`/`TRe.parses` (R68) |
| `TRe.parses`, `pcreAt`, `pcreMatches`, `pcreFirst`, `endOk`, `capsInit` | SKIP | the specification (PCRE's backtracking order); `parses_sound`, `parses_complete` tie it to `Matches` |
| `vmTrace`, `capState`, `leafConts` | HAS | `capState_length`, `capState_keys`, `capMatch_trace` (R68: threads ≤ `leafConts` + 1) |
| `capTexts`, `locCaps`, `capProgOf`, `capCompile`, `capCi`, `locUsesCaps`, `hasCapRef` | HAS | `locCaps_pcre`, `locCaps_infix`, `capProgOf_matches`, `capCi_ok`, `elabLocation_capProg` (R68) |
| `Vars.lookup` (`$1` … `$9`), `takeVarName`, `capOr`, `isCapName`, `varRefs` | HAS | `lookup_cap`, `lookup_isSome_iff` (R28), `vector_cap_names` |
| `upCaps`, `capSplit`, `capRefAt`, `Upstream.capTail` | HAS / TRANSITIVE | `vector_cap_refused`; the target built from it is R17/R53 (`route_proxy_target_clean`, `route_proxy_uri_confined`) |

## Config

| Function | Label | Theorems |
|---|---|---|
| `lex`, `takeQuoted`, `unescape`, `lexAux`, `takeWord` | HAS | `vector_lex_escapes`, `takeQuoted_escaped`, `lex_roundtrip` (R27) |
| `parseDirectives`, `parseBlock`, `takeArgs` | HAS | `parseDirectives_roundtrip`, `vector_parse_shape`, `vector_unterminated` |
| `elabConfig`, `mainStep`, `elabHttp`, `httpStep`, `eventsStep`, `sslConflict` | HAS | `elabConfig_auth_faithful` (R27), `elabConfig_closed_world`, `_headers_ok`, `_rejects_security_in_location` (R28), `elabConfig_ssl_consistent`, `vector_ssl_conflict` (R38) |
| `argsError`, `argRefs`, `routeVarKnown`, `redirectTextError`, `returnRedirectText`, `schemePrefix`, `leadingVar`, `authText` | HAS | `argsError_expanding`, `argsError_literal`, `accepted_args`, `vector_args_refused` (R28), `redirectTarget_accepted_host` (R33) |
| `Vars.lookup`, `argValue`, `cookieValue`, `httpVarField` | HAS | `lookup_isSome_iff`, `vector_request_vars` |
| `elabServer`, `serverStep`, `addLocation`, `locKey` | HAS | `elabServer_locations`, `elabServer_authBasic`, `elabServer_return_first` (R27), `elabServer_no_self_proxy` |
| `checkSelfProxy`, `selfProxy`, `proxyHitsListen`, `loopbackHost`, `loopHostNorm`, `withDefaultListen` | HAS | `elabConfig_no_self_proxy` (R35), `vector_proxy_config` |
| `proxySetArgs`, `proxySetRefused`, `proxyVarKnown`, `varRefs` | HAS | `vector_proxy_config` (vectors: refused names, duplicates, unknown variables); the proxy layer drops refused names whatever the configuration (`usableSets_not_refused`, R36) |
| `elabLocation`, `locStep`, `locHead` | HAS | `elabLocation_closed_world`, `_authBasic`, `_return_first` (R27) |
| `classify`, `Known.ofName`, `securityRejected`, `silentDirectives`, `ignoredDirectives` | HAS | `classify_accepted`, `classify_security`, `securityNames_not_ignored` (R28), `vector_closed_world` |
| `elabSetting`, `setOnce`, `headerArgs`, `errorPageArgs`, `authArg` | HAS | `elabSetting_auth_basic`, `_other_keeps_auth`, `_headers_ok`, `_errorPages_ok`; `fold_auth_at_most_once` (R27) |
| `Settings.merge` (via `effective`) | HAS | `effective_nearest`, `effective_addHeaders_whole`, `effective_errorPages_whole` |
| `parseReturn`, `returnCodeOk` | HAS | `parseReturn_code` (R19), `elabLocation_return_first` |
| `errorPageCodeOk`, `framingHeaders` | HAS | `elabConfig_headers_ok` (R28), `vector_config_framing` |
| `checkTryFiles` | HAS | `vector_try_files_code_paths` (vector) |
| `serverNameOk` | HAS | `vector_server_select` (vector: trailing wildcards refused) |
| `parseListen`, `parseSize`, `parseTime` | HAS | `vector_listen`, `vector_listen_parse` (a host name is refused, R28), `vector_sizes` (vectors) |
| `serverNameRedirect`, `checkRedirectHost` | HAS | `elabServer_redirect_host`, `elabConfig_redirect_host` (R33) |
| `regexShadows`, `shadowWarnings`, `shadowWarning`, `guardCovers`, `regexMayMatchUnder`, `mergedSettings`, `Settings.authOn`, `Settings.guards` | HAS | `regexShadows_sound`, `elabConfig_no_shadow`, `elabConfig_warnings`, `shadowWarnings_nil`, `vector_regex_shadow_*`, `vector_regex_shadow_return` (R15) |
| `aliasWarnings` | HAS | `elabConfig_ok` (warnings only, no effect on the configuration); `vector_alias_confined` for the 404 it warns about |
| `globMatch`, `includeMatch`, `includePatternOk` | HAS | `globMatch_iff`, `includeMatch_iff` (glob(3)'s `*` and leading-dot rule), `vector_include_glob` |
| `typesEntries` | HAS | `vector_types_last_wins` (vector) |
| `parseUpstream` | WORTH | the `proxy_pass` URL parser has no full theorem; `parseUpstream_uri_rooted` (R40d) states that its URI part starts with `/`; otherwise its result is used as given by `route_proxy_target` (R17) |
| `needArgs`, `noBlock`, `oneArg`, `pathArg`, `sizeArg`, `levelArg`, `flagArg`, `onOff`, `notAllowed`, `misplaced`, `blockBody`, `foldBody`, `*Own` | TRANSITIVE | the `elab*` theorems (argument checks: a wrong argument only refuses the configuration) |
| `configWarnings`, `ignoredWarning` | HAS | `elabConfig_warns_ignored` (R54): every directive of `ignoredDirectives` at main, `http`, `server` and `location` level is warned about; `vector_directive_classes` |
| `errorLogArgs` | SKIP | a no-effect directive |
| `Known.all`, `Known.ctxs`, `Known.isSetting`, `Ctx.name` | SKIP | tables the closed-world theorems quantify over |

## Route

| Function | Label | Theorems |
|---|---|---|
| `selectLocation`, `matchesLoc`, `isPrefixLoc`, `regexHit`, `longest` | HAS | `selectLocation_eq_nginxSelect` (equal to nginx's documented algorithm), `selectLocation_total`, `selectLocation_sound`, `_exact`, `_longest`, `_regex`, `_prefix_no_regex`, `_noRegex_wins`, `mutants_refuted` (R4, R5) |
| `selectServer`, `serversOn`, `bestWildcard`, `wildScore`, `nameMatches`, `isSuffixB` | HAS | `selectServer_port`, `_exact`, `_wildcard`, `_fallback`, `bestWildcard_longest`, `nameMatches_*`, `selectServer_exact_first`, `selectServer_wildcard_first`, `bestWildcard_first`, `vector_server_wildcard_step`, `selectServer_no_host`, `vector_empty_server_name` (R24) |
| `localServers`, `Server.keepListens`, `Listen.onAddr`, `Listen.onAny`, `listenAddr`, `ClientAddr.unmapped`, `HttpConf.atLocal`, `Config.atLocal` | HAS | `selectServer_local`, `localServers_mem`, `onAddr_iff`, `onAny_iff`, `atLocal_servers`, `vector_listen_address` (R24) |
| `route`, `serveStatic`, `serveDir` | HAS | `route_confined`, `route_serves_under`, `route_serves_root_file`, `route_serves_alias_file`, `route_outside_irrelevant`, `route_lists_only_if_enabled`, `route_error_code`, `route_redirect_origin`, `serveDir_rule` (R7–R11, R19, R33), `route_proxy_origin` (R40d) |
| `tryFiles`, `fsTarget`, `aliasLeaves`, `tryFilesCode` | HAS | `tryFiles_uri_serves_request_file` (R12), `tryFiles_crossLoc_noLeak`, `tryFilesCode_error`, `fsTarget_ok` (R7), `route_serves_alias_file` (R10), `route_alias_leaves`, `vector_alias_confined` |
| `internalTarget` | HAS | `internalTarget_segments_safe`, `internalTarget_query_ok` (R13) |
| `retAction`, `redirectCodes` | HAS | `retAction_spec`, `route_redirect_origin` (R33) |
| `redirectLocation`, `redirectTarget`, `locEncode`, `uriEsc`, `redirectVars`, `splitScheme`, `hasAuthority`, `authEncode`, `pathStart`, `locByteOk`, `isSlashB`, `authEndB`, `schemeByte` | HAS | `vector_redirect_encoded`, `locEncode_ok`, `redirectLocation_shape`, `redirectTarget_shape`, `redirectTarget_form`, `redirectTarget_authority`, `redirectTarget_written_host`, `redirectTarget_accepted_host`, `vector_open_redirect` (R33) |
| `dirRedirect` | HAS | `dirRedirect_plain` (R33) |
| `expand`, `expandAux`, `takeVarName`, `isVarChar` | HAS | `expand_plain`, `expand_from`, `vector_expand` |
| `Vars.lookup` | HAS | `lookup_server_name` (R25); `request_uri` by unfolding in R25 |
| `Server.primaryName` | HAS | `vector_server_name` (vector) |
| `effective` | HAS | `effective_nearest`; R27 through `elabConfig_auth_faithful` |
| `withQuery`, `joinSegs`, `dropTrailingSlash`, `defaultRoot`, `defaultLocation`, `Kind`, `Action`, `Step` | SKIP | definitions the specs are stated with |

## Response

| Function | Label | Theorems |
|---|---|---|
| `renderHead`, `renderField`, `cleanName`, `cleanValue` | HAS | `renderHead_lines`, `_names_safe`, `_values_safe`, `cleanName_tchar` (R18); `renderHead_status_line`, `renderField_shape`, `renderHead_no_ws_after_start` (R40c); `renderHead_grammar`, `proxyHead_grammar`, `renderField_fieldLine`, `parseField_renderField` (R70, grammar from the ABNF in `SpecGrammar.lean`) |
| `simpleWire`, `bodyless` | HAS | `simpleWire_bodyless`, `simpleWire_framed` (R19), `simpleWire_205` (R38) |
| `fileResponse`, `rangeFor`, `rangeResponse`, `resolveRange` | HAS | `fileResponse_body_in_file`, `_partial`, `_content_headers`, `_status`, `_lastModified`, `rangeFor_get`, `rangeFor_head`, `rangeResponse_framed`, `resolveRange_in_file`, `_first_last_spec`, `_conform`, `resolveRange_other_unit` (R19, R20, R37, R38, R47) |
| `condOutcome`, `noSelection` | HAS | `answerRequest_noSelection`, `noSelection_methods`, `condFinal_spec` (R71) |
| `fileAnswer`, `preconditions`, `Cond`, `FileAnswer` | HAS | `fileAnswer_rfc` (equal to RFC 9110 §13.2.2 step by step, `rfcFileAnswer`), `fileAnswer_304`, `_part_requires`, `_not_get`, `preconditions_none`, `vector_preconditions` (R21, R37) |
| `etagMatches`, `ifMatchHolds`, `ifRangeHolds`, `strongMatch`, `weakMatch`, `opaqueTag`, `weakTag`, `tagList`, `etag` | HAS | `etagMatches_iff`, `ifMatchHolds_iff`, `ifRangeHolds_date`, `etag_injective`, `etag_chars` (R21, R37) |
| `parseHttpDate`, `parseImfDate`, `parseRfc850Date`, `parseAsctimeDate`, `instantOf`, `instantAt`, `civilZ`, `zOfCivil`, `yoeOf`, `mpOf` | HAS | `parseHttpDate_httpDate` (round trip for every date 1970–9999), `zOfCivil_civilZ`, `vector_http_date_formats`, `rfc850Year_range` (R37) |
| `lastModified` | HAS | `lastModified_le`, `fileResponse_lastModified` (R38) |
| `num2?`, `num4?`, `digitVal?`, `monthNum?`, `longDayNames`, `rfc850Year` | TRANSITIVE | `parseHttpDate_httpDate`, `vector_http_date_formats` |
| `acceptsGzip`, `aeItems`, `aeRefused`, `qZero` | HAS | `acceptsGzip_refused`, `_sound`, `_star` (R22); `acceptsGzip_ignores_empty` (R40b) |
| `gzipApplies`, `gzipMaxSize`, `mimeBase` | HAS | `gzipApplies_requires` (R22), `vector_gzip_types` |
| `htmlEscape`, `autoindexHref`, `autoindexPage`, `autoindexRow`, `padTo`, `entryLe` | HAS | `htmlEscape_no_markup`, `autoindexHref_relative`, `_attr_safe`, `autoindexPage_shape` (R23) |
| `mimeFor`, `extOf`, `builtinTypes` | HAS | `mimeFor_spec`, `extOf_lowercase`, `vector_mime` |
| `httpDate`, `civil` | HAS | `httpDate_imf` (R47: the IMF-fixdate grammar for every second 1970–9999), `httpDate_length`, `civil_ranges`, `vector_http_date`, `vector_http_date_end` |
| `statusLine`, `reason` | HAS | `vector_status` (vector) |
| `weakEtag` | TRANSITIVE | `filePlan_gzip` |
| `errorPage`, `listingDate`, `pad2`, `dayNames`, `monthNames`, `crlf` | SKIP | page text and date formatting (lengths are framed by R19) |
| `serverName` | HAS | `serverName_product` (R40c) |

## Auth and Crypt

| Function | Label | Theorems |
|---|---|---|
| `basicOk` | HAS | `basicOk_exact` (R16, iff), `basicOk_sound`, `basicOk_client`, `basicOk_none` |
| `basicOkTimed`, `authRun`, `fileRounds`, `runMatches`, `cryptPadded` | HAS | `basicOk_eq_timed` (`@[csimp]`, in `Auth.lean`), `authRun_bounds`, `basicOkTimed_runs` (R16: one run, rounds plus padding = `fileRounds`), `fileRounds_bounds`, `runMatches_pad`, `runMatches_some`, `cryptPadded_fst`, `saltWork_bounded` |
| `basicCreds`, `b64Decode`, `b64Encode`, `b64Val`, `b64Groups`, `b64Char` | HAS | `basicCreds_encode`, `basicCreds_user_no_colon`, `b64_roundtrip`, `b64_len_mod4_refused` |
| `parseUsers` | HAS | `parseUsers_fields`, `parseUsers_append` (file order), `parseUsers_line` (one entry per line) (R16, R42d), `vector_parseUsers` |
| `parseCrypt5` | HAS | `parseCrypt5_glibc_bounds`, `verifyCrypt_refuses_unparsed` (R16) |
| `verifyCrypt`, `maxPasswordLen` | HAS | `verifyCrypt_long_password`, `verifyCrypt_iff_drepper` (R16); vector: `LeanNginxVectors.verifyCrypt_drepper_rounds1000`, `_other` |
| `unusableUsers` | HAS | `unusableUsers_iff` |
| `authDenied`, `routeAuth` | HAS | `authDenied_iff`, `routeAuth_denied`, `_access_denied`, `_allowed`, `_cases`, `_content_checks`, `_content_authorized`, `_file_authorized` (R14, R15, R39) |
| `authChallenge`, `errorExtraHeaders` | HAS | `authChallenge_valid`, `errorExtraHeaders_405`, `errorExtraHeaders_401` (R26, R32), `authChallenge_quoted` (R40c), `challenge_of`, `serveRequest_challenged` (R72) |
| `realmQuoted` | HAS | `authChallenge_quoted`, `realmQuoted_ok` (R40c) |
| `qdtextB`, `quotedPairB`, `qsBody`, `qsUnescape` | SKIP | the RFC 9110 quoted-string grammar the specs are stated with |
| `sha` | HAS | `sha_fips_empty`, `_abc`, `_two_block` (LeanTLS's kernel-checked vectors) |
| `repeatB`, `repeatBFast` | HAS | `cryptWork_bounded` (R16), `repeatB_fast` |
| `sha256CryptRaw`, `cryptRound`, `bitParts`, `cryptEncode256`, `b64From24`, `cycleTo` | HAS | `crypt_eq_drepper` (R16): equal to `Drepper.sha256Crypt`, Drepper's document step by step, for every input; `LeanNginxVectors.drepper_reference_vector` checks that description on Drepper's `rounds=1000` vector (kernel, not certified) |

## Access (`allow`/`deny`, `Access.lean`; specs in `SpecAccess.lean`)

| Function | Label | Theorems |
|---|---|---|
| `accessAllowed`, `firstMatch`, `accessDenied` | HAS | `accessAllowed_spec`, `firstMatch_spec`, `firstMatch_none`, `accessDenied_iff`, `accessDenied_none`, `accessDenied_deny_all`, `vector_access_decision` (R39) |
| `accessView`, `isV4Mapped`, `AccessRule.v4Side` | HAS | `accessView_spec`, `vector_access_decision` (R39) |
| `cidrMatch`, `prefixMask`, `AccessAddr.matches` | HAS | `cidrMatch_iff_bits`, `cidrMatch_iff_div`, `prefixMask_testBit`, `matches_spec`, `vector_cidr` (R39) |
| `parseAccessAddr`, `parseV4`, `parseV6`, `parseOctet`, `parseHex16`, `parseGroups`, `splitDoubleColon`, `maskNet`, `digitsVal` | HAS | `parseAccessAddr_len` (R39), `vector_parse_access` (vectors, not a theorem against RFC 4291's grammar) |
| `accessArg`, `accessWarning` | HAS | `accessArg_ok`, `elabSetting_allow`, `elabSetting_deny` (R39), `vector_access_config` |
| `guardedLoc` | HAS | `route_tryFiles_denied` (R39), `tryFiles_crossLoc_noLeak` |

## Serve

| Function | Label | Theorems |
|---|---|---|
| `serveRequest`, `serveLoop`, `hopOf`, `ServeCtx.hop` | HAS | `serveRequest_file_authorized`, `_content_authorized`, `_confined`, `serveLoop_*`, `serveLoop_exhausted` (R29); `serveRequest_content_access`, `_access_denied`, `_deny_all`, `serveLoop_content_access` (R39); `serveRequest_challenged`, `serveLoop_challenged`, `hopOf_challenged` (R72: every 401 carries its challenge); `serveRequest_proxy_len` (R74) |
| `errorFinal`, `allowFor`, `addFor`, `addHeaderCodes` | HAS | `serveRequest_405_allow`, `serveRequest_errorPage_headers` (R32), `filePlan_gzip` |
| `frame`, `Frame.rejectCode`, `skipNL`, `isNL`, `maxHead`, `bodyLimit` | HAS | `frame_ready`, `frame_incremental`, `frame_reject`, `frame_reject_sent`, `frame_bad_parse` (R30), `frame_head_bounded` (R40b), `frame_chunked`, `frame_chunked_prefix` (R34), `frame_needHead_append`, `noEndBefore_zero`, `bodyLimit_spec` |
| `keepAfter`, `connHeader`, `closesStream` | HAS | `keepAfter_spec` (R30), `proxy_keep` |
| `hostShape`, `regNameByte`, `v6Byte`, `portOk` | HAS | `hostOk_shape`, `vector_host_shape` (issue #8) |
| `filePlan`, `gzipHeaders`, `fileTag`, `fileVary` | HAS | `filePlan_error`, `filePlan_plain`, `filePlan_gzip`, `filePlan_304`, `gzipHeaders_spec`, `fileTag_fileVary` (R37), `filePlan_head`, `filePlan_304_no_length`, `fileResponse_cases`, `filePlan_fields_distinct` (R40c), `filePlan_dropField` (R61) |
| `connStep`, `ConnStep`, `firstLine`, `pipeline` | HAS | `connStep_spec`, `connStep_serve_wire`, `connStep_chunked_wire`, `connStep_readBody_append`, `connStep_incremental`, `connStep_bad`, `connStep_refuse_closes`, `parseRequest_conflict_400`, `pipeline_sound` (R42a), `conn_bounds` (R42b) |
| `chunkNext`, `ChunkNext` | HAS | `chunkNext_spec`, `chunkLoop_feed`, `connStep_chunked_wire` (R42a, R34) |
| `headTimeoutMs`, `clientHeaderTimeoutMs`, `clientBodyTimeoutMs`, `sendTimeoutMs` | HAS | R42b (the values; their enforcement by the sweeper is trusted) |
| `clientOf`, `requestVars`, `userTable`, `usersFor`, `pickIdentityBy` | HAS | `clientOf_spec`, `requestVars_spec`, `serveRequest_vars`, `usersFor_userTable`, `pickIdentityBy_spec` (R42d, R39, R25, R16) |
| `pickIdentityAt` | HAS | `pickIdentityAt_local`, `pickIdentityAt_cert`, `pickIdentityAt_wildcard`, `vector_cert_local_address`, `vector_cert_local_default` (R76) |
| `answerRequest`, `misdirected`, `certServer`, `SStep.mapFinal` | HAS | `answerRequest_locations` (R33), `answerRequest_misdirected`, `misdirected_tls`, `certServer_sni`, `certServer_none`, `certServer_port`, `misdirected_https_plain`, `answerRequest_plain`, `answerRequest_tls_same`, `sstep_mapFinal_run` (R38), `answerRequest_dropField`, `answerRequest_headers`, `serveLoop_congr` (R61) |
| `condFinal` | HAS | `condFinal_spec`, `preconditions_none` (R37), `condFinal_proxy` (R47) |
| `tooLargeCode`, `lineEnd` | HAS | `tooLargeCode_spec`, `lineEnd_spec` (R38), `frame_head_bounded` (R40b), `frame_reject_sent` (R30) |
| `logEscape`, `logEscapeByte`, `accessLine`, `cycleLogLine` | HAS | `logEscape_safe`, `logEscape_no_lf`, `accessLine_one_line`, `cycleLogLine_safe` (R32) |
| `cycleFinal`, `maxHops` | HAS | `serveLoop_exhausted` (R29) |
| `continueWire`, `plainOnTlsFinal`, `plainOnTlsPage`, `baseHeaders` | HAS | `continueWire_bytes`, `plainOnTls_400`, `baseHeaders_spec` |
| `hostFor` | WORTH | `$host`: the request's host (RFC 3986 shape by `hostOk_shape`) or a configured name. Redirects no longer use it (`hopOf_redirect_location`, issue #8); no theorem of its own |
| `Step.andThen`, `SStep.run`, `ServeCtx.loc`, `.eff`, `.vars` | SKIP | plumbing the loop theorems are stated with |

## Chunked

| Function | Label | Theorems |
|---|---|---|
| `chunkFeed`, `chunkVerdict`, `BodyStep.after`, `ChunkSt.feed`, `.run`, `.step`, `.pending`, `.afterSize`, `.stopped` | HAS | `chunkFeed_complete`, `_sound`, `_no_lookahead`, `_bad_final`, `_limit`, `_append`, `chunked_unique`, `vector_chunked` (R34) |
| `extStep`, `extRun`, `extEnd`, `qdtext`, `qpByte`, `hexValue`, `sizeDigitsOk`, `extOk`, `Chunk.ok`, `Chunk.wire`, `trailerWire`, `trailerLen`, `trailerOk`, `chunkedWire`, `chunkedOk` | TRANSITIVE | the grammar side of `chunkFeed_complete`/`_sound` (R34) |

## Proxy

| Function | Label | Theorems |
|---|---|---|
| `upstreamFields`, `forwardable`, `hopByHop`, `connTokens`, `needsLength`, `wireName` | HAS | `upstreamFields_host`, `_cl`, `forwardable_spec` (R31), `upstreamFields_forwarded`, `upstreamFields_connection` (lemmas for R40d's `proxyPlan` theorems), `upstreamFields_no_te`, `forwardable_conditional` (R62) |
| `upstreamHead`, `upstreamLine` | HAS | `upstreamHead_lf` (R31), `upstreamLine_lf` (`upstreamHead` is no longer used by the shell; `proxyHead` is) |
| `parseUpstreamHead`, `upstreamVerdict`, `upstreamFraming` | HAS | `parseUpstreamHead_spec`, `upstreamVerdict_final`, `upstreamFraming_spec` (R31), `upstreamVerdict_interim` (R35), `upstreamFraming_class` (R62), `upstreamVerdict_http10_te` (R34), `upstream_ws_refused`, `parseUpstreamHead_values_trimmed` (R40b) |
| `clientFields`, `relayable`, `hiddenUpstream`, `notFraming` | HAS | `clientFields_cl`, `clientFields_te`, `relayable_spec` (R31), `clientFields_relayed`, `clientFields_relayed_exact`, `clientFields_date`, `relayable_disjoint_generated` (R40d) |
| `relayMode`, `relayCounted`, `relayTake`, `UpFrame.delimited` | HAS | `relay_counted` (R31), `proxy_keep` |
| `upHeadStep`, `UpHeadStep`, `upstreamTimeoutMs` | HAS | `upHeadStep_spec`, `upHeadStep_incremental` (R42c), `conn_bounds` (R42b) |
| `RelaySt.feed`, `.start`, `.run`, `.waiting`, `.complete`, `RelayOut` | HAS | `relay_counted_run`, `relay_chunks_run`, `relay_close_nothing`, `relay_keep_framed` (R42c) |
| `Dechunk.feed`, `.step`, `.feedAux`, `.afterSize`, `encodeChunk`, `hexNum` | HAS | `dechunk_exact` (R31), `dechunk_incremental`; no longer used by the shell (upstream chunked bodies go through `RelaySt.chunks`, R42c) |
| `upstreamErrorCode` | HAS | `upstreamErrorCode_spec` |
| `upstreamHost` | WORTH | the `Host` value sent upstream (`host[:port]` from the configuration); `upstreamFields_host` covers whatever value it is given |
| `maxInterim`, `maxChunkDigits` | SKIP | constants (bounds on 1xx answers and chunk-size digits) |

## ProxyManners

| Function | Label | Theorems |
|---|---|---|
| `proxyPlan`, `proxyFields`, `mfFields`, `maxForwards` | HAS | `proxyPlan_forward`, `_loop`, `_via`, `_options_zero`, `_options_dec`, `_options_bad`, `_other` (R35); `_set_empty`, `_set_value`, `_host`, `_cl`, `_no_hop` (R36); `_host_first`, `_connection`, `_no_te`, `_forwarded`, `_filter_owned` (R40d, R34) |
| `viaHas`, `viaValue`, `viaWords` | HAS | `viaHas_of_mem`, `proxyPlan_via` (R35) |
| `usableSets`, `dedupSets`, `setValue`, `setHost` | HAS | `usableSets_not_refused`, `usableSets_nodup`, `setValue_not_refused` (R36); `setHost_valid`, `proxyPlan_host_valid`, `vector_set_host` (R75: only a valid authority replaces the upstream's `Host`) |
| `proxyHead` | HAS | `proxyHead_lf` (R36), `proxyHead_request_line`, `proxyHead_host_first` (R40d) |
| `interimWire` | HAS | `interimWire_spec` (R35), `vector_interim` |
| `proxyLookup`, `expandWith`, `expandProxy`, `addXForwardedFor`, `httpVarField` | HAS | `vector_proxy_plan` (vectors only: what each variable expands to is not stated for all inputs) |

## Shell.lean (the connection code, generic over its effects; specs over the model `ShellModel.lean`)

| Function | Label | Theorems |
|---|---|---|
| `serveConn`, `connLoop`, `bodyStep`, `readStep`, `readBody`, `readChunked`, `closeConn` | HAS | `sat_serveConn_plain`, `sat_serveConn_tls`, `connTrace_end` (R43), `sat_connLoop`, `HeadReads` in `Exchange` (R63), `tls_records` (R64) |
| `handle`, `sendAnswer`, `runServe`, `accessLog` | HAS | `sat_handle`, `sat_sendAnswer`, `sat_runServe`, `sat_accessLog` (through R43: `Handled`) |
| `sendSimple`, `sendFinalSimple`, `sendErrorPage`, `baseHeadersAt`, `baseHeadersNow`, `dateFor`, `sendB` | HAS | `sat_sendSimple_bytes`, `sat_sendSimple_ch`, `sat_sendErrorPage_ch` (R43: `HeadOk`) |
| `sendFile`, `sendFileRange`, `skipFile`, `sendPieces` | HAS | `sendFileRange_bytes` (R44), `run_skipFile`, `run_sendPieces` |
| `proxyRequest`, `proxyOn`, `askUpstream`, `readUpHead`, `readFinal`, `relayBody`, `relayLoop`, `sendRelayOut` | HAS | `sat_proxyRequest`, `sat_proxyOn` (R45), `sat_connect` |
| `bytesOf`, `bigFuel`, `logTime` | SKIP | conversion, a constant, log formatting |

`Prefix.lean`: `absolutize`, `absServer`, `absLocation`, `absSettings`, `resolveIn`, `isAbs` are
HAS: `absolutize_effective`, `absolutize_text_faithful`, `resolveIn_spec`, `vector_hackme_config`
(R46). The configuration text's location heads, `root`, `alias` and `auth_basic_user_file`:
`elabConfig_text_faithful`, `elabLocation_text` (R46).

## TLS link (`TlsLink.lean`; specs in `SpecTls.lean`, R73)

| Function | Label | Theorems |
|---|---|---|
| `tlsLinkOf` | HAS | `tlsLinkOf_send`, `tlsLinkOf_close`, `tlsLinkOf_recv`, `tls_wire` (R73), `tlsContract` |
| LeanTLS `writeOp` (over its model) | HAS | `writeOp_eq`, `writeOp_wire`, `writeOp_ok`, `write_wire` (with KeyUpdate: `keyUpdateOp_ok`, `sendSealed_eq`, `chunks_spec`) |
| LeanTLS `closeOp`, `readOp` (over its model) | HAS | `closeOp_wire`; `readOp_okPres`, `readLoop_okPres`, `handlePost_okPres`, `onKeyUpdate_okPres` (reads send only KeyUpdates) |
| `linkOp`, `linkProg` | HAS | `linkOp_wire`, `linkProg_close`, `tls_wire` (R73) |

## Main.lean

What is left in `Main.lean` is the effects (`ioOps`, `tcpLink`, `tlsLink`) that `Shell.lean` runs
on; the rows below are from the audit before the shell was split off, and name where each
decision lives.

| Function | Label | Where the decision lives now |
|---|---|---|
| `handle` | EXTRACT | `answerRequest` (R38: 421, `condFinal`), `serveRequest` (R29), `cycleFinal`/`cycleLogLine` (R29, R32), `hopOf_redirect_location` (R33: `Location` sent as routed, never from `Host`) |
| `connLoop`, `readStep`, `readBody`, `readChunked` | EXTRACT | `connStep` (R42a, which asks `frame`, R30), `chunkNext` (R42a, R34), `keepAfter`/`connHeader` (R30), `headTimeoutMs`, `bodyLimit` (R42b), `continueWire`, `plainOnTlsFinal`; trusted: the I/O does what the step says |
| `proxyRequest`, `readUpHead`, `relayLoop`, `relayBody`, `sendRelayOut` | EXTRACT | `proxyPlan`, `proxyHead` (R35, R36), `upstreamVerdict`, `interimWire` (R35), `clientFields`, `relayMode`, `upstreamErrorCode` (R31), `upHeadStep`, `RelaySt.feed` (R42c) |
| `sendFile`, `sendFileRange` | EXTRACT | `filePlan`, `fileResponse` (R20); the range is reached by reading (Lean's file handles have no seek) |
| `sendSimple`, `sendFinalSimple`, `sendErrorPage` | EXTRACT | `simpleWire` (R19), `errorFinal` |
| `accessLog`, `logTime` | EXTRACT | `accessLine`, `logEscape` (R32); `logTime` only formats the clock |
| `pickIdentity` | EXTRACT | `pickIdentityAt` over the whole configuration and the connection's local address (`localServers`), certificate choice through `certServer` (R76, R42d, R38) |
| `expandIncludes`, `globFiles`, `loadConfig` | OK-IO | file reading before `elabConfig` (R27/R28 are about the expanded tree); which names a pattern matches is the pure `includeMatch` in `Config.lean`; an `include` with a block or a pattern `includePatternOk` refuses is an error; the prefix resolution moved to `Prefix.lean` (R46) |
| `statPath`, `exactNames`, `caselessDir`, `runStep`, `runServe`, `listDir` | OK-IO | answer `stat` questions; exact names on case-insensitive file systems (Requirements, outside item 2) |
| `serveConn` | EXTRACT | `Config.atLocal` of the local address (`getSockName`, R24) and `clientOf` of the peer (`getPeerName`, R42d); reading the socket addresses is trusted |
| `recvW`, `sendW`, `sweeper`, `withWatch`, `connectUpstream`, `bindListen`, `acceptLoop`, `tcpLink`, `sendB`, `closeConn` | OK-IO | sockets, enforcing timeouts, TLS handshake, workers |
| `tlsLink` | EXTRACT | `tlsLinkOf` (`TlsLink.lean`): `tlsLinkOf_send`, `tlsLinkOf_close`, `tlsLinkOf_recv`; what it puts on the wire, `tls_wire` (R73); `Main` passes only the socket's shutdown and the read limit |
| `readFileCached`, `gzipCached`, `dateFor`, `baseHeadersIO` | OK-IO | caches and the clock (`Date` is the one header value the shell chooses) |
| `parseOpts`, `usage`, `main` | OK-IO | command line |

The per-request variables are `requestVars` (`$request_uri := originTarget`, `$host := hostFor`,
`$remote_addr` and the client from the peer, `$server_name := primaryName`; R42d). What is left to
the shell is listed under "Outside this contract", item 1.

## Feature stream (R48–R54, 2026-12-11)

| Function | Status | Evidence |
|---|---|---|
| `rangeSpecs`, `parseByteSpec`, `ByteSpec.sel`, `rangeOfParts`, `partsLen` | HAS | `resolveRange_first_last_spec`, `resolveRange_parts_spec`, `vector_range_nginx`, `vector_range_invalid` (R50), `rangeSpecs_first_last` |
| `occursIn`, `boundaryOf`, `partFields`, `encapsulated`, `multipartBody`, `pickBoundary`, `multipartAnswer` | HAS | `multipartAnswer_spec` (R50), `vector_boundary`, `occursIn_append`, `pickBoundary_free` |
| `chunkOut`, `relayFields`, `chunkHead`, `chunkWire`, `lastChunk`, `RelaySt.feedChunked`, `RelaySt.eofChunked`, `RelaySt.close` | HAS | `chunkOut_spec`, `relay_lastChunk_complete`, `vector_relay_close`, `vector_rechunk` (R48) |
| `dropFragment` | HAS | `dropFragment_spec`, `vector_fragment` (R51), `parseRequest_head_lines` (R1) |
| `pageReason`, `hasPage`, `errorBody`, `ctypeField` | HAS | `vector_nginx_pages`, `errorBody_nopage` (R51), `simpleWire_framed` (R19) |
| `splitTags`, `tagList` | HAS | `vector_tag_list` (R49), `etagMatches_iff` (R21) |
| `proxyPathOk`, `proxyTo` | HAS | `route_proxy_uri_confined` (R53), `proxyTo_eq`, `proxyTo_proxy`, `vector_proxy_off_by_slash`; `route_proxy_len`, `vector_proxy_len` (R74: forwarded targets at most `maxTarget`, else 414) |
| `plainPlan` | HAS | `filePlan_plain`, `filePlan_head` |
| `readPieces`, `readFileRange`, `readParts`, `sendMultipart`, `sendFileAs`, `noRange` (Shell) | HAS | `sat_readFileRange_bytes`, `sat_readParts_bytes`, `sat_sendMultipart_bytes` (R44), `sat_sendFileAs`, `sat_sendFile` |
| `sendRelayChunk`, `sendPiece`, `relayEof` (Shell) | HAS | `sat_sendRelayChunk`, `sat_sendPiece`, `sat_relayEof`, `sat_relayLoop` (R45: `relayRunE`) |
| `Env.boundarySeq` (Main) | OK-IO | the boundary counter's storage (`Ops.boundarySeq`; any seed is proved safe, R50) |

## Feature stream 2 (R55–R60, 2026-12-11)

| Function | Status | Evidence |
|---|---|---|
| `reqTry`, `reqLevel`, `leak`, `reqNodeAfter`, `reqStale`, `limitDelayMs` | HAS | `reqTry_spec`, `reqTry_spec_fresh`, `limit_req_first_then_refused`, `limitDelayMs_spec` (R55); `reqTry_none_iff`, `reqTry_head`, `reqTry_evicts`, `reqTry_other` (R69) |
| `Table.putEvict`, `Table.floor`, `Table.eff`, `Table.slot`, `reqMerge`, `drained` | HAS | `putEvict_self`, `_floor`, `_other`, `_full`, `_bounded`, `_size` (Proofs/Limit), `reqTry_evicts`, `reqTry_other` (R69), `limit_req_window` (R55 over eviction) |
| `Table.put`, `Table.lookup`, `Table.bucket`, `bucketPut`, `keySet`, `zoneSets` | HAS | `table_put_self`, `table_put_other`, `table_put_bounded` (Proofs/Limit), `limit_zone_memory` (R57) |
| `limitDecide`, `reqAll`, `connAll`, `connFree`, `connAcquire`, `connRelease`, `Limiter.init` | HAS | `limit_req_window` (R55, over every call sequence), `limit_conn_bound`, `connAcquire_at_limit` (R56), `limitDecide_progress`, `limit_zone_memory` (R57) |
| `gateAt`, `Gates.after`, `ServeCtx.gate`, `ServeCtx.hopAt`, `ServeCtx.limits` | HAS | `serveLoop_limit_ask`, `hopAt_refused`, `serveRequest_limit_first`, `serveRequest_limit_refused` (R57) |
| `rateArg`, `zoneSpec`, `reqZoneArgs`, `connZoneArgs`, `limitReqArgs`, `limitConnArgs`, `checkLimitZones`, `limitWorkers` | HAS / TRANSITIVE | `rateArg_vectors` (R55), `elabConfig_limitWorkers`, `elabHttp_zones` (Proofs/Config); argument parsers pinned by smoke `-t` checks |
| `absIndex`, `serveDir` | HAS | `serveDir_rule` (R58), `serveDir_redirects`, `serveDir_confined` |
| `portAfterHost`, `authText` | HAS | `redirectTarget_accepted_host`, `vector_args_refused` (R33: `$host:$server_port`) |
| `argsError` (index, `error_page =code`, regex `server_name`) | HAS | `argsError_literal` (R58), `accepted_supported`, `elabConfig_refuses_unsupported` (R59) |
| `checkRun`, `basicOkCost`, `ctEq`, `shaBlocks`, `workBound` | HAS | `authCost_uniform`, `authCost_length_only`, `basicOkCost_uniform`, `ctEq_is_eq`, `shaBlocks_is_pad`, `basicOk_runs_checkRun` (R60) |
| `serveGated`, `Env.limiter`, the `finally` around `handleGated` (Main) | OK-IO | the clock (`max now last`), sleeping the delay, at most 3 reruns, freeing the places `limitDecide` took |

## Third round (R69–R72, 2026-12-12)

| Function | Status | Evidence |
|---|---|---|
| `sameSecond`, `fileTag` | HAS | `fileTag_sameSecond`, `fileTag_older` (R71), `filePlan_error` |
| `withoutRange`, `plainPlan` (206 `Vary`), `filePlan` (multipart `Vary`) | HAS | `filePlan_plain`, `filePlan_multipart_vary` (R71) |
| `serveRequest` (fields read) | HAS | `serveRequest_headers` (R71: only `Authorization`) |
| `framingHeaders` | HAS | `framingHeaders_connection_specific` (R71), `elabConfig_headers_ok` (R28) |
| `returnCodeOk`, `parseReturn`, `tryFilesCode`, `limitStatusArg` | HAS | `parseReturn_not401`, `tryFilesCode_ne_401`, `limitStatusArg_ne_401`, `refused_401_vectors` (R72) |
| `Shell.readFinal` (interim heads, uncapped) | HAS | `sat_readFinal` (R45 over the model) |

## Open gaps (WORTH)

1. `parseUpstream`: a round-trip or shape theorem for `proxy_pass http://host[:port][/uri]`.
2. `hostFor` and `upstreamHost`: the hosts written into `Location` and the upstream `Host` are
   free of CR/LF and come from the request's (R2-clean) host or the configuration.
3. Regex captures (`$1`…`$9`): done (R68). Open: the closure work per byte (`expS`) is bounded
   only through the thread bound times the pattern size, not by its own theorem; named groups
   and captures in `alias`/`proxy_set_header` are refused.
4. Regex: the remaining syntax (groups, `.`, `?`, `+`) against a PCRE semantics rather than
   vectors. (The work bound for a whole URI is now proved, `regex_finite_states`; the bound is a
   constant of the pattern that can be exponential in its size.)
