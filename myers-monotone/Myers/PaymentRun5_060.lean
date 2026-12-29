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

-- Estimated work 240
theorem pay5_0360 : Group ([[7,6,4,3,2,1,14,13,12,0,11,9,10,5,8],
    [7,6,4,2,1,0,13,12,11,10,8,9,3,5],
    [7,6,3,2,1,0,13,12,11,10,8,9,4,5],
    [7,5,3,2,1,0,13,12,11,10,8,9,4,6],
    [6,5,3,2,1,0,13,12,11,10,8,9,4,7],
    [6,5,3,2,1,0,13,12,11,10,7,9,4,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 261
theorem pay5_0361 : Group ([[6,5,3,2,1,0,12,11,10,8,7,9,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 241
theorem pay5_0362 : Group ([[6,5,4,2,1,0,11,10,9,8,3,7]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 93
theorem pay5_0363 : Group ([[6,5,3,2,1,0,11,10,9,8,4,7]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[6,5,3,2,1,0,11,10,9,8,4,7],
    [7,6,4,3,2,1,0,12,11,10,9,5,8],
    [8,6,4,3,2,1,0,13,12,11,10,5,9,7],
    [7,6,4,3,2,1,0,13,12,11,10,5,9,8],
    [7,6,4,3,2,1,12,0,11,10,9,5,8],
    [8,6,4,3,2,1,13,0,12,11,10,5,9,7],
    [7,6,4,3,2,1,13,0,12,11,10,5,9,8],
    [7,6,3,2,1,0,12,11,10,9,4,5,8],
    [7,6,3,2,1,0,12,11,10,9,4,8,5],
    [7,5,3,2,1,0,12,11,10,9,4,8,6],
    [6,5,3,2,1,0,12,11,10,9,4,8,7],
    [6,5,3,2,1,0,12,11,10,8,4,9,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 256
theorem pay5_0364 : Group ([[6,5,3,2,1,0,11,10,9,8,4,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 385
theorem pay5_0365 : Group ([[7,6,4,3,2,1,0,12,11,10,9,5,8],
    [8,6,4,3,2,1,0,13,12,11,10,5,9,7],
    [7,6,4,3,2,1,0,13,12,11,10,5,9,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
