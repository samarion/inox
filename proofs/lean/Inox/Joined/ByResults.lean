/- Copyright 2009-2026 EPFL, Lausanne -/
module


@[expose] public section


/-!
# The mode of the classes of functions

Whether the classes of the codes relate functions by their results (`Inox/Joined/PerClass.lean`), as
the link asks for where functions are total and the input compares ones that take functions.
-/

namespace Inox.Joined

/-- Whether the classes of the codes relate functions by their results. -/
class ByResults where
  on : Bool

end Inox.Joined
