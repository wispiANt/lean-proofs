module

public import Four.CertSharp

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

def A4 : Autos 4 6 where
  act := fun i j => Autos.index 4 (([[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]] : List (List ℕ))[i.val]!.getD j.val 0)
  comp := fun i j => Autos.index 6 (([[0, 1, 2, 3, 4, 5], [1, 0, 4, 5, 2, 3], [2, 3, 0, 1, 5, 4], [3, 2, 5, 4, 0, 1], [4, 5, 1, 0, 3, 2], [5, 4, 3, 2, 1, 0]] : List (List ℕ))[i.val]!.getD j.val 0)
  minus := fun i => Autos.index 4 (([0, 1, 2, 3] : List ℕ).getD i.val 0)

theorem valid4 : A4.Valid := by constructor <;> decide +kernel

def A5 : Autos 5 4 where
  act := fun i j => Autos.index 5 (([[0, 1, 2, 3, 4], [0, 2, 4, 1, 3], [0, 3, 1, 4, 2], [0, 4, 3, 2, 1]] : List (List ℕ))[i.val]!.getD j.val 0)
  comp := fun i j => Autos.index 4 (([[0, 1, 2, 3], [1, 3, 0, 2], [2, 0, 3, 1], [3, 2, 1, 0]] : List (List ℕ))[i.val]!.getD j.val 0)
  minus := fun i => Autos.index 5 (([0, 4, 3, 2, 1] : List ℕ).getD i.val 0)

theorem valid5 : A5.Valid := by constructor <;> decide +kernel

def A6 : Autos 6 2 where
  act := fun i j => Autos.index 6 (([[0, 1, 2, 3, 4, 5], [0, 5, 4, 3, 2, 1]] : List (List ℕ))[i.val]!.getD j.val 0)
  comp := fun i j => Autos.index 2 (([[0, 1], [1, 0]] : List (List ℕ))[i.val]!.getD j.val 0)
  minus := fun i => Autos.index 6 (([0, 5, 4, 3, 2, 1] : List ℕ).getD i.val 0)

theorem valid6 : A6.Valid := by constructor <;> decide +kernel

def A7 : Autos 7 6 where
  act := fun i j => Autos.index 7 (([[0, 1, 2, 3, 4, 5, 6], [0, 2, 4, 6, 1, 3, 5], [0, 3, 6, 2, 5, 1, 4], [0, 4, 1, 5, 2, 6, 3], [0, 5, 3, 1, 6, 4, 2], [0, 6, 5, 4, 3, 2, 1]] : List (List ℕ))[i.val]!.getD j.val 0)
  comp := fun i j => Autos.index 6 (([[0, 1, 2, 3, 4, 5], [1, 3, 5, 0, 2, 4], [2, 5, 1, 4, 0, 3], [3, 0, 4, 1, 5, 2], [4, 2, 0, 5, 3, 1], [5, 4, 3, 2, 1, 0]] : List (List ℕ))[i.val]!.getD j.val 0)
  minus := fun i => Autos.index 7 (([0, 6, 5, 4, 3, 2, 1] : List ℕ).getD i.val 0)

theorem valid7 : A7.Valid := by constructor <;> decide +kernel

end UI4.Small.Cert
