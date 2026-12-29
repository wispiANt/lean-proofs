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
theorem pay3_0036 : Group ([[3,1,5,0,4,2],
    [4,2,6,0,5,1,3],
    [4,1,6,0,5,2,3],
    [3,1,6,0,5,2,4],
    [3,1,5,6,0,4,2]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 540
theorem pay3_0037 : Group ([[3,1,5,0,6,4,2]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 37
theorem pay3_0038 : Group ([[3,4,0,5,1,2]] : List (List ℕ)) (Word.level 3 2 (Word.maxSize 3 3) 2 (Word.listed [[3,4,0,5,1,2],
    [4,5,1,0,6,2,3],
    [4,5,1,6,0,2,3],
    [4,5,0,6,1,2,3],
    [3,5,0,6,1,2,4],
    [3,4,0,6,1,5,2]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

end Myers.Payment
