module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 140
theorem pay3_0000 : Group ([[1,0,3,2],
    [1,3,0,2],
    [2,0,3,1],
    [2,3,0,1],
    [1,0,4,3,2]] : List (List ℕ)) (run 3 2 2 3) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 540
theorem pay3_0001 : Group ([[1,3,0,4,2]] : List (List ℕ)) (run 3 2 2 3) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 315
theorem pay3_0002 : Group ([[1,3,4,0,2],
    [1,4,0,3,2],
    [2,0,4,1,3],
    [2,0,4,3,1],
    [2,1,0,4,3]] : List (List ℕ)) (run 3 2 2 3) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

end Myers.Payment
