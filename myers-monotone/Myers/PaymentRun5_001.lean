module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentThin

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 207
theorem pay5_0006 : Group ([[3,5,1,6,0,4,2]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[4,6,1,7,0,5,2,3],
    [3,6,1,7,0,5,2,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 324
theorem pay5_0007 : Group ([[4,6,1,7,0,5,2,3],
    [3,6,1,7,0,5,2,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 88
theorem pay5_0008 : Group ([[2,5,1,6,0,4,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 352
theorem pay5_0009 : Group ([[1,3,4,0,2],
    [1,4,0,3,2],
    [2,0,4,1,3],
    [2,0,4,3,1],
    [2,1,0,4,3],
    [2,1,4,0,3]] : List (List ℕ)) (run 5 14 2 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 47
theorem pay5_0010 : Group ([[2,1,0,5,4,3]] : List (List ℕ)) (Word.level 5 2 (Word.maxSize 5 3) 14 (Word.listed [[2,1,0,5,4,3],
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
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 191
theorem pay5_0011 : Group ([[2,1,0,5,4,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
