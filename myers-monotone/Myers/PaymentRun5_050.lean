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

-- Estimated work 160
theorem pay5_0300 : Group ([[8,5,3,2,1,13,12,0,11,10,7,9,4,6],
    [8,4,3,2,1,13,12,0,11,10,7,9,5,6],
    [8,4,3,2,1,13,12,0,11,10,6,9,5,7],
    [7,4,3,2,1,13,12,0,11,10,6,9,5,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 400
theorem pay5_0301 : Group ([[7,4,3,2,1,12,11,0,10,9,5,8,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 409
theorem pay5_0302 : Group ([[6,4,3,2,1,12,11,0,10,9,5,8,7]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[7,5,3,2,1,13,12,0,11,10,6,9,4,8],
    [7,4,3,2,1,13,12,0,11,10,6,9,8,5],
    [7,4,3,2,1,13,12,0,11,10,5,9,8,6],
    [6,4,3,2,1,13,12,0,11,10,5,9,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 160
theorem pay5_0303 : Group ([[7,5,3,2,1,13,12,0,11,10,6,9,4,8],
    [7,4,3,2,1,13,12,0,11,10,6,9,8,5],
    [7,4,3,2,1,13,12,0,11,10,5,9,8,6],
    [6,4,3,2,1,13,12,0,11,10,5,9,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 330
theorem pay5_0304 : Group ([[6,4,3,2,1,12,11,0,10,8,5,9,7],
    [6,4,3,2,1,11,10,9,0,8,5,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 313
theorem pay5_0305 : Group ([[7,4,3,2,1,12,11,10,0,9,6,8,5],
    [7,4,3,2,1,12,11,10,0,9,5,8,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
