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

-- Estimated work 400
theorem pay5_0114 : Group ([[9,7,5,4,2,1,14,0,13,12,11,8,10,3,6],
    [9,6,5,4,2,1,14,0,13,12,11,7,10,3,8],
    [8,6,5,4,2,1,14,0,13,12,11,7,10,3,9],
    [8,6,5,3,2,1,13,0,12,11,10,7,9,4],
    [9,7,5,3,2,1,14,0,13,12,11,8,10,4,6],
    [9,6,5,3,2,1,14,0,13,12,11,7,10,4,8],
    [8,6,5,3,2,1,14,0,13,12,11,7,10,4,9],
    [8,6,4,3,2,1,13,0,12,11,10,7,9,5],
    [9,7,4,3,2,1,14,0,13,12,11,8,10,5,6],
    [9,6,4,3,2,1,14,0,13,12,11,7,10,5,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 400
theorem pay5_0115 : Group ([[8,6,4,3,2,1,14,0,13,12,11,7,10,5,9],
    [8,5,4,3,2,1,13,0,12,11,10,6,9,7],
    [7,5,4,3,2,1,13,0,12,11,10,6,9,8],
    [8,6,4,3,2,1,14,0,13,12,11,7,10,9,5],
    [8,5,4,3,2,1,14,0,13,12,11,6,10,9,7],
    [7,5,4,3,2,1,14,0,13,12,11,6,10,9,8],
    [7,5,4,3,2,1,13,0,12,11,10,6,8,9],
    [8,6,4,3,2,1,14,0,13,12,11,7,9,10,5],
    [8,5,4,3,2,1,14,0,13,12,11,6,9,10,7],
    [7,5,4,3,2,1,14,0,13,12,11,6,9,10,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 117
theorem pay5_0116 : Group ([[8,5,4,3,2,1,13,0,12,11,10,7,9,6]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,5,4,3,2,1,13,0,12,11,10,7,9,6],
    [9,6,5,4,2,1,14,0,13,12,11,8,10,3,7],
    [9,6,5,3,2,1,14,0,13,12,11,8,10,4,7],
    [9,6,4,3,2,1,14,0,13,12,11,8,10,5,7],
    [9,5,4,3,2,1,14,0,13,12,11,8,10,6,7],
    [9,5,4,3,2,1,14,0,13,12,11,7,10,8,6],
    [8,5,4,3,2,1,14,0,13,12,11,7,10,9,6],
    [8,5,4,3,2,1,14,0,13,12,11,7,9,10,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 320
theorem pay5_0117 : Group ([[8,5,4,3,2,1,13,0,12,11,10,7,9,6],
    [9,6,5,4,2,1,14,0,13,12,11,8,10,3,7],
    [9,6,5,3,2,1,14,0,13,12,11,8,10,4,7],
    [9,6,4,3,2,1,14,0,13,12,11,8,10,5,7],
    [9,5,4,3,2,1,14,0,13,12,11,8,10,6,7],
    [9,5,4,3,2,1,14,0,13,12,11,7,10,8,6],
    [8,5,4,3,2,1,14,0,13,12,11,7,10,9,6],
    [8,5,4,3,2,1,14,0,13,12,11,7,9,10,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 383
theorem pay5_0118 : Group ([[7,5,4,2,1,0,11,10,9,8,6,3],
    [8,6,4,2,1,0,12,11,10,9,7,3,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 260
theorem pay5_0119 : Group ([[8,5,4,2,1,0,12,11,10,9,7,3,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
