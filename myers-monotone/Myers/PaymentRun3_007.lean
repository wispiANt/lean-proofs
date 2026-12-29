module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 346
theorem pay3_0021 : Group ([[3,2,0,6,5,1,4],
    [3,1,0,6,5,4,2],
    [2,1,0,6,5,4,3]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 37
theorem pay3_0022 : Group ([[2,1,5,0,4,3]] : List (List ℕ)) (Word.level 3 2 (Word.maxSize 3 3) 2 (Word.listed [[2,1,5,0,4,3],
    [3,2,6,0,5,1,4],
    [3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3],
    [2,1,5,0,6,4,3]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

-- Estimated work 221
theorem pay3_0023 : Group ([[2,1,5,0,4,3],
    [3,2,6,0,5,1,4]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

end Myers.Payment
