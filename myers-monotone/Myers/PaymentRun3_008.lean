module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 353
theorem pay3_0024 : Group ([[3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 133
theorem pay3_0025 : Group ([[2,1,5,0,6,4,3]] : List (List ℕ)) (Word.level 3 3 (Word.maxSize 3 4) 2 (Word.listed [[4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4],
    [4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

-- Estimated work 464
theorem pay3_0026 : Group ([[4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4],
    [4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4]] : List (List ℕ)) (run 3 2 4 1) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

end Myers.Payment
