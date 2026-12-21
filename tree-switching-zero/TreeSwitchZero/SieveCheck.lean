module

public import TreeSwitchZero.SieveBuckets
public import TreeSwitchZero.EnumerationSlice
public import TreeSwitchZero.BatchScreen

@[expose] public section


/-! The last sieve has one surviving spectrum. Its repeated zero and
eleven distinct blocks leave no excess over the ordinary block bound. -/
namespace TreeSwitchZero.Enumeration
open CensusCheck Shape

def data22 : List (List (List ℤ)) :=
  [[[0],[0],[-1],[1],[-2],[2],[-2,0],[-1,-1],[-1,1],
    [1,-2,-1],[-1,-2,1],[3,0,-6,0]]]

theorem valid22 : Valid 22 data22 := valid_of_check (by decide +kernel)

def certify22 (a b : Shape) : Bool :=
  !(selected 22 (fork a b)) || explains 22 data22 (fork a b)

def verify22 (m : ℕ) : Bool :=
  joinAll 17 certify22 10 (generate m m m) (generate (22-m) (22-m) m)

end TreeSwitchZero.Enumeration
