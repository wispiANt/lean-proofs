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

-- Estimated work 332
theorem pay5_0894 : Group ([[7,4,3,2,12,1,11,0,10,9,8,5,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 318
theorem pay5_0895 : Group ([[6,4,3,2,12,1,11,0,10,9,8,5,7]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[7,5,4,3,13,2,12,1,0,11,10,9,6,8],
    [8,5,4,3,14,2,13,1,0,12,11,10,7,9,6],
    [8,5,4,3,14,2,13,1,0,12,11,10,6,9,7],
    [7,5,4,3,14,2,13,1,0,12,11,10,6,9,8],
    [7,4,3,2,13,1,12,0,11,10,9,5,8,6],
    [6,4,3,2,13,1,12,0,11,10,9,5,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay5_0896 : Group ([[7,5,4,3,13,2,12,1,0,11,10,9,6,8],
    [8,5,4,3,14,2,13,1,0,12,11,10,7,9,6],
    [8,5,4,3,14,2,13,1,0,12,11,10,6,9,7],
    [7,5,4,3,14,2,13,1,0,12,11,10,6,9,8],
    [7,4,3,2,13,1,12,0,11,10,9,5,8,6],
    [6,4,3,2,13,1,12,0,11,10,9,5,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 207
theorem pay5_0897 : Group ([[6,4,3,2,12,1,11,0,10,9,7,8,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 378
theorem pay5_0898 : Group ([[6,4,3,2,11,1,10,9,0,8,7,5],
    [7,5,3,2,12,1,11,10,0,9,8,4,6],
    [7,4,3,2,12,1,11,10,0,9,8,5,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 260
theorem pay5_0899 : Group ([[6,4,3,2,12,1,11,10,0,9,8,5,7],
    [6,4,2,1,11,0,10,9,8,7,3,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
