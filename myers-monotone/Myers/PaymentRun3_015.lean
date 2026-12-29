module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 295
theorem pay3_0045 : Group ([[3,5,6,0,1,2,4],
    [3,4,6,0,1,5,2],
    [3,4,5,6,0,1,2]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 66
theorem pay3_0046 : Group ([[4,5,6,7,0,1,2,3]] : List (List ℕ)) (Word.level 3 3 (Word.maxSize 3 4) 2 (Word.listed [[4,5,6,7,0,1,2,3],
    [5,6,7,8,0,1,2,3,4],
    [4,6,7,8,0,1,2,3,5],
    [4,5,7,8,0,1,2,6,3],
    [4,5,6,7,8,0,1,2,3],
    [5,6,7,8,9,0,1,2,3,4],
    [4,6,7,8,9,0,1,2,3,5],
    [4,5,6,7,0,8,1,2,3],
    [5,6,7,8,0,9,1,2,3,4],
    [4,6,7,8,0,9,1,2,3,5]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

-- Estimated work 498
theorem pay3_0047 : Group ([[4,5,6,7,0,1,2,3],
    [5,6,7,8,0,1,2,3,4],
    [4,6,7,8,0,1,2,3,5]] : List (List ℕ)) (run 3 2 4 1) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

end Myers.Payment
