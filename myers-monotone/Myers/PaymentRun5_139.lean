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

-- Estimated work 151
theorem pay5_0834 : Group ([[6,5,4,2,11,1,0,10,9,8,7,3]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 292
theorem pay5_0835 : Group ([[7,6,4,2,12,1,0,11,10,9,8,3,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 293
theorem pay5_0836 : Group ([[6,5,4,2,12,1,0,11,10,9,7,3,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 405
theorem pay5_0837 : Group ([[6,5,3,2,11,1,0,10,9,8,7,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 371
theorem pay5_0838 : Group ([[7,6,3,2,12,1,0,11,10,9,8,4,5]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,7,4,3,13,2,1,0,12,11,10,9,5,6],
    [9,8,4,3,14,2,1,0,13,12,11,10,6,5,7],
    [9,7,4,3,14,2,1,0,13,12,11,10,5,6,8],
    [8,7,4,3,14,2,1,0,13,12,11,10,5,6,9],
    [8,7,4,3,14,2,1,0,13,12,11,9,5,10,6],
    [8,7,4,3,13,2,1,12,0,11,10,9,5,6],
    [9,7,4,3,14,2,1,13,0,12,11,10,5,6,8],
    [8,7,4,3,14,2,1,13,0,12,11,10,5,6,9],
    [8,7,4,3,14,2,1,13,0,12,11,9,5,10,6],
    [8,7,3,2,13,1,0,12,11,10,9,4,5,6],
    [8,6,3,2,13,1,0,12,11,10,9,4,5,7],
    [7,6,3,2,13,1,0,12,11,10,9,4,5,8],
    [7,6,3,2,13,1,0,12,11,10,8,4,9,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay5_0839 : Group ([[8,7,4,3,13,2,1,0,12,11,10,9,5,6],
    [9,8,4,3,14,2,1,0,13,12,11,10,6,5,7],
    [9,7,4,3,14,2,1,0,13,12,11,10,5,6,8],
    [8,7,4,3,14,2,1,0,13,12,11,10,5,6,9],
    [8,7,4,3,14,2,1,0,13,12,11,9,5,10,6],
    [8,7,4,3,13,2,1,12,0,11,10,9,5,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
