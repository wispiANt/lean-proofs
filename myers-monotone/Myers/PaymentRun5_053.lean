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

-- Estimated work 314
theorem pay5_0318 : Group ([[6,5,3,2,1,12,11,0,10,9,7,8,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 278
theorem pay5_0319 : Group ([[6,5,3,2,1,11,10,9,0,8,7,4],
    [7,6,3,2,1,12,11,10,0,9,8,4,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 173
theorem pay5_0320 : Group ([[5,4,3,2,1,0,10,9,8,7,6]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[7,6,5,3,2,1,0,12,11,10,9,8,4],
    [8,7,5,3,2,1,0,13,12,11,10,9,4,6],
    [7,6,4,3,2,1,0,12,11,10,9,8,5],
    [6,5,4,3,2,1,0,12,11,10,9,7,8],
    [7,6,4,3,2,1,0,13,12,11,10,8,9,5],
    [7,6,5,3,2,1,12,0,11,10,9,8,4],
    [8,7,5,3,2,1,13,0,12,11,10,9,4,6],
    [7,6,4,3,2,1,12,0,11,10,9,8,5],
    [6,5,4,3,2,1,12,0,11,10,9,7,8],
    [7,6,4,3,2,1,13,0,12,11,10,8,9,5],
    [6,5,4,2,1,0,11,10,9,8,7,3],
    [7,6,4,2,1,0,12,11,10,9,8,3,5],
    [6,5,4,2,1,0,12,11,10,9,7,3,8],
    [6,5,3,2,1,0,11,10,9,8,7,4],
    [7,6,3,2,1,0,12,11,10,9,8,4,5],
    [5,4,3,2,1,0,11,10,9,8,6,7],
    [6,5,3,2,1,0,12,11,10,9,7,8,4],
    [6,5,3,2,1,0,12,11,10,8,7,9,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 197
theorem pay5_0321 : Group ([[7,6,5,3,2,1,0,12,11,10,9,8,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 167
theorem pay5_0322 : Group ([[8,7,5,3,2,1,0,13,12,11,10,9,4,6]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,7,5,3,2,1,0,13,12,11,10,9,4,6],
    [9,8,6,4,3,2,1,0,14,13,12,11,10,5,7],
    [9,8,6,4,3,2,1,14,0,13,12,11,10,5,7],
    [9,8,6,3,2,1,0,14,13,12,11,10,4,5,7],
    [9,8,5,3,2,1,0,14,13,12,11,10,4,6,7],
    [9,7,5,3,2,1,0,14,13,12,11,10,4,6,8],
    [8,7,5,3,2,1,0,14,13,12,11,10,4,6,9],
    [8,7,5,3,2,1,0,14,13,12,11,9,4,10,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 320
theorem pay5_0323 : Group ([[8,7,5,3,2,1,0,13,12,11,10,9,4,6],
    [9,8,6,4,3,2,1,0,14,13,12,11,10,5,7],
    [9,8,6,4,3,2,1,14,0,13,12,11,10,5,7],
    [9,8,6,3,2,1,0,14,13,12,11,10,4,5,7],
    [9,8,5,3,2,1,0,14,13,12,11,10,4,6,7],
    [9,7,5,3,2,1,0,14,13,12,11,10,4,6,8],
    [8,7,5,3,2,1,0,14,13,12,11,10,4,6,9],
    [8,7,5,3,2,1,0,14,13,12,11,9,4,10,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
