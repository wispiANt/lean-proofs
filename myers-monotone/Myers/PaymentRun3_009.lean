module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 37
theorem pay3_0027 : Group ([[2,4,0,5,1,3]] : List (List ℕ)) (Word.level 3 2 (Word.maxSize 3 3) 2 (Word.listed [[2,4,0,5,1,3],
    [3,5,1,0,6,2,4],
    [3,5,1,6,0,2,4],
    [3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

-- Estimated work 163
theorem pay3_0028 : Group ([[2,4,0,5,1,3],
    [3,5,1,0,6,2,4]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 540
theorem pay3_0029 : Group ([[3,5,1,6,0,2,4]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

end Myers.Payment
