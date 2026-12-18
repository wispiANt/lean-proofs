module
public import Krivine.Reduction

@[expose] public section
namespace Krivine.Cert
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def upper2 : List (List ℕ) := [[0, 360, 150], [360, 600, 300], [150, 300, 150]]
def lower2 : List (List ℕ) := [[60, 0, 150], [0, 360, 300], [150, 300, 150]]
theorem bound2 : Bound 2 := by
  apply checked 2 upper2 lower2
  decide +kernel

def upper3 : List (List ℕ) := [[168, 4788, 20412, 5124], [4788, 47796, 50820, 15372], [20412, 50820, 46452, 15372], [5124, 15372, 15372, 5124]]
def lower3 : List (List ℕ) := [[0, 5796, 252, 5124], [5796, 4116, 21252, 15372], [252, 21252, 35700, 15372], [5124, 15372, 15372, 5124]]
theorem bound3 : Bound 3 := by
  apply checked 3 upper3 lower3
  decide +kernel

def upper4 : List (List ℕ) := [[0, 392256, 1263600, 2178144, 363096], [392256, 2930688, 9488448, 7250688, 1452384], [1263600, 9488448, 15345504, 9574848, 2178576], [2178144, 7250688, 9574848, 5944320, 1452384], [363096, 1452384, 2178576, 1452384, 363096]]
def lower4 : List (List ℕ) := [[432, 335232, 916272, 864, 363096], [335232, 2156544, 1408320, 2191104, 1452384], [916272, 1408320, 4265568, 5676480, 2178576], [864, 2191104, 5676480, 4948992, 1452384], [363096, 1452384, 2178576, 1452384, 363096]]
theorem bound4 : Bound 4 := by
  apply checked 4 upper4 lower4
  decide +kernel

end Krivine.Cert
