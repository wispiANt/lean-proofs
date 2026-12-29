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

-- Estimated work 185
theorem pay5_1002 : Group ([[3,1,6,0,5,4,2]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[4,2,7,1,0,6,5,3],
    [5,3,8,1,0,7,6,2,4],
    [5,2,8,1,0,7,6,3,4],
    [4,2,8,1,0,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 309
theorem pay5_1003 : Group ([[4,2,7,1,0,6,5,3],
    [5,3,8,1,0,7,6,2,4],
    [5,2,8,1,0,7,6,3,4],
    [4,2,8,1,0,7,6,3,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 169
theorem pay5_1004 : Group ([[2,1,6,0,5,4,3]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[3,2,7,1,0,6,5,4],
    [4,3,8,1,0,7,6,2,5],
    [4,2,8,1,0,7,6,5,3],
    [3,2,8,1,0,7,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 182
theorem pay5_1005 : Group ([[3,2,7,1,0,6,5,4],
    [4,3,8,1,0,7,6,2,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 245
theorem pay5_1006 : Group ([[4,2,8,1,0,7,6,5,3],
    [3,2,8,1,0,7,6,5,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 217
theorem pay5_1007 : Group ([[2,1,5,6,0,4,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
