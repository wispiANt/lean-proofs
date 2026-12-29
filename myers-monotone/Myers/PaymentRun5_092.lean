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

-- Estimated work 115
theorem pay5_0552 : Group ([[5,4,3,2,1,10,0,9,8,7,6]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[6,5,4,2,1,11,0,10,9,8,7,3],
    [7,6,4,2,1,12,0,11,10,9,8,3,5],
    [6,5,4,2,1,12,0,11,10,9,7,3,8],
    [6,5,3,2,1,11,0,10,9,8,7,4],
    [7,6,3,2,1,12,0,11,10,9,8,4,5],
    [5,4,3,2,1,11,0,10,9,8,6,7],
    [6,5,3,2,1,12,0,11,10,9,7,8,4],
    [6,5,3,2,1,12,0,11,10,8,7,9,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 253
theorem pay5_0553 : Group ([[6,5,4,2,1,11,0,10,9,8,7,3]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 405
theorem pay5_0554 : Group ([[7,6,4,2,1,12,0,11,10,9,8,3,5]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,7,5,3,2,13,1,0,12,11,10,9,4,6],
    [9,8,5,3,2,14,1,0,13,12,11,10,4,6,7],
    [9,7,5,3,2,14,1,0,13,12,11,10,4,6,8],
    [8,7,5,3,2,14,1,0,13,12,11,10,4,6,9],
    [9,7,5,3,2,14,1,13,0,12,11,10,4,6,8],
    [8,7,5,3,2,14,1,13,0,12,11,10,4,6,9],
    [8,7,4,2,1,13,0,12,11,10,9,3,5,6],
    [8,6,4,2,1,13,0,12,11,10,9,3,5,7],
    [7,6,4,2,1,13,0,12,11,10,9,3,5,8],
    [7,6,4,2,1,13,0,12,11,10,8,3,5,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 400
theorem pay5_0555 : Group ([[8,7,5,3,2,13,1,0,12,11,10,9,4,6],
    [9,8,5,3,2,14,1,0,13,12,11,10,4,6,7],
    [9,7,5,3,2,14,1,0,13,12,11,10,4,6,8],
    [8,7,5,3,2,14,1,0,13,12,11,10,4,6,9],
    [9,7,5,3,2,14,1,13,0,12,11,10,4,6,8],
    [8,7,5,3,2,14,1,13,0,12,11,10,4,6,9],
    [8,7,4,2,1,13,0,12,11,10,9,3,5,6],
    [8,6,4,2,1,13,0,12,11,10,9,3,5,7],
    [7,6,4,2,1,13,0,12,11,10,9,3,5,8],
    [7,6,4,2,1,13,0,12,11,10,8,3,5,9]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 416
theorem pay5_0556 : Group ([[6,5,4,2,1,12,0,11,10,9,7,3,8]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,7,5,3,2,14,1,0,13,12,11,9,4,10,6],
    [8,6,5,3,2,14,1,0,13,12,11,9,4,10,7],
    [7,6,5,3,2,14,1,0,13,12,11,9,4,10,8],
    [8,6,5,3,2,14,1,13,0,12,11,9,4,10,7],
    [7,6,5,3,2,14,1,13,0,12,11,9,4,10,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay5_0557 : Group ([[8,7,5,3,2,14,1,0,13,12,11,9,4,10,6],
    [8,6,5,3,2,14,1,0,13,12,11,9,4,10,7],
    [7,6,5,3,2,14,1,0,13,12,11,9,4,10,8],
    [8,6,5,3,2,14,1,13,0,12,11,9,4,10,7],
    [7,6,5,3,2,14,1,13,0,12,11,9,4,10,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
