module

public import Joined.Location.LocationPrecisionTheorem
public import Joined.Location.LocationPrefixFit

@[expose] public section

namespace Window.Location


theorem location (hH : Stmt_H) (_hH' : Stmt_H') : Stmt_19_1 :=
  location_theorem hH


theorem precision (hH : Stmt_H) (_hH' : Stmt_H') : Stmt_20_1 :=
  precision_theorem hH

end Window.Location
