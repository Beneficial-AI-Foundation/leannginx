import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Configuration

namespace LeanNginxProofs

/-- If 'nginx -t' accepts a configuration, the server runs exactly what its text says: servers and locations in the order written, each location's alias from its own block and its root, password file and password setting from the nearest block that sets them, relative root and alias paths resolved against the -p prefix, the password file against the configuration file's directory, as nginx does, and quoted text decoded as nginx decodes it. Reading the files and expanding include is assumed to be done correctly ('nginx -t' refuses an include with a block, or with a pattern other than '*' in the file name, instead of reading it in part). -/
theorem the_configuration_means_what_its_text_says : LeanNginxSpec.the_configuration_means_what_its_text_says := sorry

end LeanNginxProofs
