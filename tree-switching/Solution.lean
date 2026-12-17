module
public import TreeSwitch

/-- Partial answer to the tree part of Problem 1.6. -/
public theorem TreeSwitch.bounded_missed_multiplicity : TreeSwitch.BoundedMissedMultiplicity :=
  TreeSwitch.of_cube fun A H => TreeSwitch.cube_bound A H
