module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 491
theorem pay3_0012 : Group ([[3,2,1,0,7,6,5,4],
    [4,3,2,1,0,8,7,6,5],
    [5,3,2,1,0,9,8,7,6,4],
    [4,3,2,1,0,9,8,7,6,5],
    [4,3,2,1,8,0,7,6,5]] : List (List ℕ)) (run 3 2 4 1) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 446
theorem pay3_0013 : Group ([[5,3,2,1,9,0,8,7,6,4],
    [4,3,2,1,9,0,8,7,6,5],
    [4,3,1,0,8,7,6,2,5],
    [4,2,1,0,8,7,6,5,3],
    [3,2,1,0,8,7,6,5,4]] : List (List ℕ)) (run 3 2 4 1) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 46
theorem pay3_0014 : Group ([[3,2,1,6,0,5,4]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

end Myers.Payment
