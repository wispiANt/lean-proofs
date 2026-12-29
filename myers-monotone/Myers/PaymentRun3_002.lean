module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 47
theorem pay3_0006 : Group ([[2,1,0,5,4,3]] : List (List ℕ)) (Word.level 3 2 (Word.maxSize 3 3) 2 (Word.listed [[2,1,0,5,4,3],
    [3,2,1,0,6,5,4],
    [4,2,1,0,7,6,5,3],
    [3,2,1,0,7,6,5,4],
    [3,2,1,6,0,5,4],
    [4,2,1,7,0,6,5,3],
    [3,2,1,7,0,6,5,4],
    [3,2,0,6,5,1,4],
    [3,1,0,6,5,4,2],
    [2,1,0,6,5,4,3]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

-- Estimated work 209
theorem pay3_0007 : Group ([[2,1,0,5,4,3],
    [3,2,1,0,6,5,4]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 66
theorem pay3_0008 : Group ([[4,2,1,0,7,6,5,3]] : List (List ℕ)) (Word.level 3 3 (Word.maxSize 3 4) 2 (Word.listed [[4,2,1,0,7,6,5,3],
    [5,3,2,1,0,8,7,6,4],
    [5,3,2,1,8,0,7,6,4],
    [5,3,1,0,8,7,6,2,4],
    [5,2,1,0,8,7,6,3,4],
    [4,2,1,0,8,7,6,3,5]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

end Myers.Payment
