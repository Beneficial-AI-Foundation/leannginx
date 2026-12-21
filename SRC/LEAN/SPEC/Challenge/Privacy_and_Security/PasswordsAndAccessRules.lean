import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.PasswordsAndAccessRules

namespace LeanNginxProofs

/-- A file, a folder listing or an answer fetched from another server is handed out only if the password check of the location it comes from let the request through, also across index files, try_files and error_page (the request is routed at most 10 times, so 9 internal redirects are followed; the 10th is answered with error 500). A file is always sent from the location its own path selects, with that location's settings, and every path the server looks at is inside a folder its configuration serves. -/
theorem protected_content_needs_the_password : LeanNginxSpec.protected_content_needs_the_password := sorry

/-- In nginx a regex location can take requests under a plain (not '^~') prefix location and answer them without that location's password or allow/deny rules; 'nginx -t' warns about every such pair. When it prints no such warning, every request under a plain prefix location is answered by that location, by a longer one written under it, or by a regex location that refuses everyone the prefix location refuses; when the prefix location has a password or allow/deny rules, that regex location has no return (a return answers before the password check, as in nginx, so 'nginx -t' warns about a regex location with a return as well). -/
theorem regex_locations_cannot_quietly_skip_a_protected_prefix : LeanNginxSpec.regex_locations_cannot_quietly_skip_a_protected_prefix := sorry

/-- A login is accepted exactly when the password file's first line for that user name holds a SHA-256-crypt ('$5$') hash that the password matches, computed as Drepper's SHA-256-crypt specification describes it for every password, salt and number of rounds (written out step by step in Lean); any other kind of hash, or one outside the standard limits, lets nobody in, and passwords longer than 511 bytes are refused. Every check does the same counted work (hash rounds, lines visited, bytes compared) whatever the user name, and whatever the password up to 64 bytes, so the work does not depend on whether the user exists; how long each counted step takes on the machine is assumed, not proved. -/
theorem passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user : LeanNginxSpec.passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user := sorry

/-- allow and deny rules decide by the first rule that matches the client, as in nginx. Unless a return answers first or a request limit refuses first (as in nginx), a client the location refuses gets the 403 answer, or the page error_page sets for 403. A client refused after an internal redirect gets 403 as well, or the first error's page when it came there through an error_page for another error. In every case it gets nothing from a location that refuses it. The address checked is the connection's peer address as the operating system reports it, which no header such as X-Forwarded-For can change (behind a load balancer it is the balancer's address). -/
theorem allow_and_deny_check_the_connection_address : LeanNginxSpec.allow_and_deny_check_the_connection_address := sorry

end LeanNginxProofs
