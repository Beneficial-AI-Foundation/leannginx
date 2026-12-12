import LeanNginx.Route
/-!
# The `-p` prefix: relative paths of the configuration

nginx resolves a relative `root` or `alias` against its prefix (`-p`), and a relative
`auth_basic_user_file`, `ssl_certificate` or `include` against the directory of the configuration
file. These are the pure functions the shell (`Main.lean`) uses for it; `SpecConfigText.lean`
states what they do to an elaborated configuration.
-/
namespace LeanNginx

/-- An absolute path: it starts with `/`. -/
def isAbs (b : Bytes) : Bool := b.head? == some 47

/-- `p` resolved in directory `dir`: unchanged if absolute, else `dir/p`. -/
def resolveIn (dir : Bytes) (p : Bytes) : Bytes := if isAbs p then p else dir ++ [47] ++ p

def absSettings (pfx : Bytes) (s : Settings) : Settings :=
  { s with root := (resolveIn pfx ·) <$> s.root }

/-- A location with its `root` and `alias` resolved against the prefix. -/
def absLocation (pfx : Bytes) (l : Location) : Location :=
  { l with s := absSettings pfx l.s, alias := (resolveIn pfx ·) <$> l.alias }

/-- A server with its `root` and its locations' `root`/`alias` resolved against the prefix. -/
def absServer (pfx : Bytes) (sv : Server) : Server :=
  { sv with s := absSettings pfx sv.s, locations := sv.locations.map (absLocation pfx) }

/-- Relative `root`/`alias` paths are relative to the prefix, as in nginx; the `http` level gets
the default `root html` when it has none. -/
def absolutize (pfx : Bytes) (c : Config) : Config :=
  { c with http := { c.http with
      s := absSettings pfx { c.http.s with root := c.http.s.root <|> some defaultRoot },
      servers := c.http.servers.map (absServer pfx) } }

end LeanNginx
