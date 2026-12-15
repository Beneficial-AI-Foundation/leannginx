import LeanNginxSpec.SECONDARY_SPECS.ServingFiles
/-!
# Correctness: Serving files

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/ServingFiles.lean`, under the same names.

Assumptions (the same for every spec; see "Assumptions" in `README.md` and "Outside this
contract" in `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`): the proofs are about the server's Lean
code. The operating system's network, file and clock calls are assumed to do what the server's
model of them says, and LeanTLS's socket code what LeanTLS's model says. Trusted as well: the Lean
kernel, the Lean and C compilers, the Lean runtime and libuv, the C in `SRC/NATIVE/reuseport.c`,
LeanTLS (its own proofs and trusted base) and lean-zip (whose C primitives the server runs). Where
a spec rests on more than this, its text says so.
-/

namespace LeanNginxSpec

/--PRIMARY SPEC
In a location without return, proxy_pass or try_files, and with no return in the server, a GET
or HEAD for a path not ending in '/' makes routing look at exactly the root folder followed by
that path (with alias: the alias in place of the location's prefix, and only files inside the
alias folder: where nginx would continue the alias's last name, as 'location /p { alias /dir; }'
would map /px to /dirx, the answer is 404 and 'nginx -t' warns). Routing sends that file if it
exists, redirects to the path with '/' added (and the query) if it is a folder, and answers 404
otherwise. A directory request goes to its index file by an internal redirect (absolute or not,
as in nginx). With 'try_files $uri $uri/ …' the only file a routing step in that location sends
is the one the request names; the last entry and index files are internal redirects, answered
by the location they select.
-/
def root_alias_try_files_and_index_serve_the_named_file : Prop :=
  R9_root_serves_named_file ∧
  R10_alias_replaces_prefix ∧
  R12_try_files_uri ∧
  R58_absolute_index

/--PRIMARY SPEC
A file answer sends only bytes inside the file, as the disk returns them, with a Content-Length
equal to what a GET is sent (a HEAD gets the same head and no body); a range request gets exactly the bytes asked for and a Content-Range
saying which, several ranges get a multipart answer whose separator never occurs in the parts
(or the whole file when they add up to more than the file), and an invalid range gets error 416.
Sending the bytes is proved over a model of file reading, assuming the file does not change
while it is sent.
-/
def ranges_send_exactly_the_requested_bytes : Prop :=
  R20_ranges_in_file ∧
  R44_file_bytes ∧
  R50_ranges_multipart

/--PRIMARY SPEC
A file is sent gzip-compressed only when the client accepts gzip, did not ask for a range, 'gzip
on' is in effect and the file is at most 1 MiB. A client that refuses gzip with 'gzip;q=0' never
gets it, whatever else it lists.
-/
def gzip_is_used_only_when_allowed : Prop :=
  R22_gzip_choice

end LeanNginxSpec
