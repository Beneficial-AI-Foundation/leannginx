import LeanNginx.Shell
import LeanTLS.Server
import Std.Async
/-!
# The TLS link

What an `ssl` connection runs over (`Shell.Link`): LeanTLS's server connection (`Conn`, RFC 9846).
`Main.serveConn` builds it with `tlsLinkOf` from the accepted `Conn`, the socket's shutdown and the
watchdog's read limit; nothing else touches the connection. `SpecTls.lean` proves what it puts on
the wire over LeanTLS's model (`LeanTLS.Model.run`, the binaries' interpreter `Prog.interp` with
pure effects, `run_eq_interp`): `tlsLinkOf_send`, `tlsLinkOf_close`, R73.
-/
namespace LeanNginx
open Std.Async

/-- The TLS link of an accepted LeanTLS connection `t`: reads are `Conn.read`, application data
goes through `Conn.write` (records of type 23, with a KeyUpdate first when the key nears its usage
limit), and closing sends close_notify (`Conn.close`) and only then shuts the socket down
(`shutdown`). `limit` sets the connection's hard read deadline. -/
def tlsLinkOf (t : LeanTLS.Server.Conn) (shutdown : Async Unit) (limit : Nat → Async Unit) :
    Shell.Link Async where
  recv := t.read
  send := t.write
  close := do t.close; shutdown
  scheme := b!"https"
  sni := t.serverName.map ofStr
  limit := limit

end LeanNginx
