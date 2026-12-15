import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.FileAccess

namespace LeanNginxProofs

/-- Whatever path a request asks for, every file the server sends and every folder it lists is inside the folder set for the matching location (its root or alias), also after an index file or try_files passes the request on internally. The path is decoded only once and cleaned of '.', '..' and empty parts before it is used. This is about the paths the server builds: a symbolic link inside the folder can still point elsewhere. -/
theorem served_files_stay_inside_the_location_folder : LeanNginxSpec.served_files_stay_inside_the_location_folder := sorry

/-- Files outside the matching location's folder cannot change how the server answers a request there: two disks that agree inside that folder get the same answer, so a request cannot reveal whether a file exists elsewhere on the machine. This is proved for the server's decision within one location, before any internal redirect. -/
theorem files_outside_the_folder_cannot_change_the_answer : LeanNginxSpec.files_outside_the_folder_cannot_change_the_answer := sorry

end LeanNginxProofs
