module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 447
theorem pay3_0054 : Group ([[4,5,6,0,7,1,2,3],
    [5,6,7,0,8,1,2,3,4]] : List (List ℕ)) (run 3 2 4 1) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 269
theorem pay3_0055 : Group ([[4,6,7,0,8,1,2,3,5],
    [4,5,7,0,8,1,2,6,3]] : List (List ℕ)) (run 3 2 4 1) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 41
theorem pay3_0056 : Group ([[3,5,6,0,7,1,2,4]] : List (List ℕ)) (Word.level 3 3 (Word.maxSize 3 4) 2 (Word.listed [[3,5,6,0,7,1,2,4],
    [4,6,7,0,8,1,2,5,3],
    [3,6,7,0,8,1,2,5,4],
    [3,5,7,0,8,1,2,6,4]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

end Myers.Payment
