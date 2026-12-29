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

-- Estimated work 320
theorem pay5_0882 : Group ([[7,5,4,3,14,2,1,0,13,12,11,9,6,10,8],
    [7,5,4,3,13,2,1,12,0,11,10,9,6,8],
    [8,6,5,3,14,2,1,13,0,12,11,10,7,4,9],
    [8,6,4,3,14,2,1,13,0,12,11,10,7,5,9],
    [8,5,4,3,14,2,1,13,0,12,11,10,7,9,6],
    [8,5,4,3,14,2,1,13,0,12,11,10,6,9,7],
    [7,5,4,3,14,2,1,13,0,12,11,10,6,9,8],
    [7,5,4,3,14,2,1,13,0,12,11,9,6,10,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0883 : Group ([[7,5,4,3,13,2,1,12,11,0,10,9,6,8],
    [8,6,5,3,14,2,1,13,12,0,11,10,7,4,9],
    [8,6,4,3,14,2,1,13,12,0,11,10,7,5,9],
    [8,5,4,3,14,2,1,13,12,0,11,10,7,9,6],
    [8,5,4,3,14,2,1,13,12,0,11,10,6,9,7],
    [7,5,4,3,14,2,1,13,12,0,11,10,6,9,8],
    [7,5,4,3,14,2,1,13,12,0,11,9,6,10,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 320
theorem pay5_0884 : Group ([[7,5,4,2,13,1,0,12,11,10,9,6,3,8],
    [7,5,3,2,13,1,0,12,11,10,9,6,4,8],
    [7,4,3,2,13,1,0,12,11,10,9,6,5,8],
    [7,4,3,2,13,1,0,12,11,10,9,6,8,5],
    [7,4,3,2,13,1,0,12,11,10,9,5,8,6],
    [6,4,3,2,13,1,0,12,11,10,9,5,8,7],
    [6,4,3,2,13,1,0,12,11,10,8,5,9,7],
    [6,4,3,2,13,1,0,12,11,9,8,5,10,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 393
theorem pay5_0885 : Group ([[6,4,3,2,12,1,0,11,10,9,7,8,5]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,5,4,3,14,2,1,0,13,12,11,9,10,6,7],
    [7,5,4,3,14,2,1,0,13,12,11,9,10,6,8],
    [7,4,3,2,13,1,0,12,11,10,8,9,5,6],
    [6,4,3,2,13,1,0,12,11,10,8,9,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 160
theorem pay5_0886 : Group ([[8,5,4,3,14,2,1,0,13,12,11,9,10,6,7],
    [7,5,4,3,14,2,1,0,13,12,11,9,10,6,8],
    [7,4,3,2,13,1,0,12,11,10,8,9,5,6],
    [6,4,3,2,13,1,0,12,11,10,8,9,5,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 217
theorem pay5_0887 : Group ([[6,4,3,2,12,1,0,11,10,8,7,9,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
