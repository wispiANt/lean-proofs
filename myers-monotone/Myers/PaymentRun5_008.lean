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

-- Estimated work 110
theorem pay5_0048 : Group ([[4,3,2,1,0,8,7,6,5]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[6,5,3,2,1,0,10,9,8,7,4],
    [6,5,3,2,1,10,0,9,8,7,4],
    [6,5,3,1,0,10,9,8,7,2,4],
    [5,4,2,1,0,9,8,7,6,3],
    [6,5,2,1,0,10,9,8,7,3,4],
    [4,3,2,1,0,9,8,7,5,6],
    [5,4,2,1,0,10,9,8,6,7,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 379
theorem pay5_0049 : Group ([[6,5,3,2,1,0,10,9,8,7,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 324
theorem pay5_0050 : Group ([[6,5,3,2,1,10,0,9,8,7,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 251
theorem pay5_0051 : Group ([[6,5,3,1,0,10,9,8,7,2,4],
    [5,4,2,1,0,9,8,7,6,3]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 417
theorem pay5_0052 : Group ([[6,5,2,1,0,10,9,8,7,3,4],
    [4,3,2,1,0,9,8,7,5,6],
    [5,4,2,1,0,10,9,8,6,7,3]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 303
theorem pay5_0053 : Group ([[5,4,2,1,0,9,8,7,3,6]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
