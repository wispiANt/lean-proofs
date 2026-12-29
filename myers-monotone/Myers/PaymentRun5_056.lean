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

-- Estimated work 248
theorem pay5_0336 : Group ([[6,5,4,2,1,0,11,10,9,8,7,3]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 405
theorem pay5_0337 : Group ([[7,6,4,2,1,0,12,11,10,9,8,3,5]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,7,5,3,2,1,13,12,0,11,10,9,4,6],
    [9,8,5,3,2,1,14,13,0,12,11,10,4,6,7],
    [9,7,5,3,2,1,14,13,0,12,11,10,4,6,8],
    [8,7,5,3,2,1,14,13,0,12,11,10,4,6,9],
    [8,7,4,2,1,0,13,12,11,10,9,3,5,6],
    [8,6,4,2,1,0,13,12,11,10,9,3,5,7],
    [7,6,4,2,1,0,13,12,11,10,9,3,5,8],
    [7,6,4,2,1,0,13,12,11,10,8,3,5,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 320
theorem pay5_0338 : Group ([[8,7,5,3,2,1,13,12,0,11,10,9,4,6],
    [9,8,5,3,2,1,14,13,0,12,11,10,4,6,7],
    [9,7,5,3,2,1,14,13,0,12,11,10,4,6,8],
    [8,7,5,3,2,1,14,13,0,12,11,10,4,6,9],
    [8,7,4,2,1,0,13,12,11,10,9,3,5,6],
    [8,6,4,2,1,0,13,12,11,10,9,3,5,7],
    [7,6,4,2,1,0,13,12,11,10,9,3,5,8],
    [7,6,4,2,1,0,13,12,11,10,8,3,5,9]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 406
theorem pay5_0339 : Group ([[6,5,4,2,1,0,12,11,10,9,7,3,8]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,7,5,3,2,1,14,13,0,12,11,9,4,10,6],
    [8,6,5,3,2,1,14,13,0,12,11,9,4,10,7],
    [7,6,5,3,2,1,14,13,0,12,11,9,4,10,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 120
theorem pay5_0340 : Group ([[8,7,5,3,2,1,14,13,0,12,11,9,4,10,6],
    [8,6,5,3,2,1,14,13,0,12,11,9,4,10,7],
    [7,6,5,3,2,1,14,13,0,12,11,9,4,10,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0341 : Word.endCheck 5 14 6 (Word.listed [[7,6,4,3,2,1,12,11,0,10,9,8,5],
    [8,7,5,3,2,1,13,12,0,11,10,9,6,4],
    [8,7,4,3,2,1,13,12,0,11,10,9,6,5],
    [7,6,4,3,2,1,13,12,0,11,10,8,5,9],
    [7,6,4,3,2,1,12,11,10,0,9,8,5],
    [8,7,5,3,2,1,13,12,11,0,10,9,6,4],
    [8,7,4,3,2,1,13,12,11,0,10,9,6,5],
    [7,6,4,3,2,1,13,12,11,0,10,8,5,9],
    [8,7,4,3,2,1,13,12,11,10,0,9,6,5],
    [7,6,4,3,2,1,13,12,11,10,0,8,5,9],
    [7,6,4,2,1,0,13,12,11,10,8,5,3,9],
    [7,6,3,2,1,0,12,11,10,9,8,5,4],
    [7,6,3,2,1,0,13,12,11,10,8,5,4,9],
    [6,5,3,2,1,0,12,11,10,9,7,4,8],
    [6,5,3,2,1,0,13,12,11,10,7,4,9,8],
    [6,5,3,2,1,0,13,12,11,9,7,4,10,8]]) [6,5,3,2,1,0,11,10,9,8,7,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
