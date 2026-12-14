import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Regex
/-!
# Vocabulary of `LeanNginx.SpecRouting`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecRouting.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
set_option linter.unusedSimpArgs false
open LeanNginx

/-- The prefix locations (`location /p`, `location ^~ /p`) whose path is a prefix of `uri`. -/
def prefixMatches (locs : List Location) (uri : Bytes) : List Location :=
  locs.filter fun l => (l.kind == .pre || l.kind == .noRegex) && isPrefixB l.uri uri

/-- The greatest path length among `ps` (0 for none). -/
def maxUriLen (ps : List Location) : Nat := ps.foldr (fun l n => max l.uri.length n) 0

/-- "The location with the longest matching prefix is selected and remembered": the first, in
configuration order, of the matching prefix locations whose path is longest (two prefix
locations with the same path are refused by `nginx -t`, so the tie never arises in a
configuration). -/
def rememberedPrefix (locs : List Location) (uri : Bytes) : Option Location :=
  (prefixMatches locs uri).find? fun l => l.uri.length == maxUriLen (prefixMatches locs uri)

/-- "Regular expressions are checked, in the order of their appearance in the configuration file.
The search of regular expressions terminates on the first match." -/
def firstRegex (locs : List Location) (uri : Bytes) : Option Location :=
  locs.find? fun l => match l.kind with
    | .regex re => regexMatches re uri
    | _ => false

/-- **nginx's location selection, step by step as documented.** An exact (`=`) match ends the
search. Otherwise the longest matching prefix is remembered; if it is a `^~` location it is used.
Otherwise the first matching regex location is used, else the remembered prefix. With no
matching prefix, the first matching regex location, if any. -/
def nginxSelect (locs : List Location) (uri : Bytes) : Option Location :=
  match locs.find? (fun l => l.kind == .exact && l.uri == uri) with
  | some e => some e
  | none =>
    match rememberedPrefix locs uri with
    | some p =>
      if p.kind == .noRegex then some p
      else match firstRegex locs uri with
        | some r => some r
        | none => some p
    | none => firstRegex locs uri

end LeanNginx.Spec
