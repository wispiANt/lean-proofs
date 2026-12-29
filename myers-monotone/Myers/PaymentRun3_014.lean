module

public import Myers.WordJoin
public import Myers.WordFast

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 392
theorem pay3_0042 : Group ([[4,5,0,6,1,2,3],
    [3,5,0,6,1,2,4],
    [3,4,0,6,1,5,2]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

-- Estimated work 47
theorem pay3_0043 : Group ([[3,4,5,0,1,2]] : List (List ℕ)) (Word.level 3 2 (Word.maxSize 3 3) 2 (Word.listed [[3,4,5,0,1,2],
    [4,5,6,0,1,2,3],
    [3,5,6,0,1,2,4],
    [3,4,6,0,1,5,2],
    [3,4,5,6,0,1,2],
    [4,5,6,7,0,1,2,3],
    [3,5,6,7,0,1,2,4],
    [3,4,5,0,6,1,2],
    [4,5,6,0,7,1,2,3],
    [3,5,6,0,7,1,2,4]])) := by
  constructor
  simp only [Word.level_eq, Word.listed_eq]
  decide +kernel

-- Estimated work 260
theorem pay3_0044 : Group ([[3,4,5,0,1,2],
    [4,5,6,0,1,2,3]] : List (List ℕ)) (run 3 2 3 2) := by
  constructor
  simp only [run, Word.level_eq]
  decide +kernel

end Myers.Payment
