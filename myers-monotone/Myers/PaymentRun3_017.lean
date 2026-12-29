module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 520
theorem pay3_0051 : Group ([[3,5,7,8,0,1,2,6,4],
    [3,5,6,7,8,0,1,2,4],
    [3,5,6,7,0,8,1,2,4]] : List (List ℕ)) (run 3 2 4 1) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 46
theorem pay3_0052 : Group ([[3,4,5,0,6,1,2]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 41
theorem pay3_0053 : Group ([[4,5,6,0,7,1,2,3]] : List (List ℕ)) (Word.level 3 3 (Word.maxSize 3 4) 2 (Word.listed [[4,5,6,0,7,1,2,3],
    [5,6,7,0,8,1,2,3,4],
    [4,6,7,0,8,1,2,3,5],
    [4,5,7,0,8,1,2,6,3]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

end Myers.Payment
