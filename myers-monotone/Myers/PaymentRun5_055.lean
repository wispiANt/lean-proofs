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

-- Estimated work 117
theorem pay5_0330 : Group ([[7,6,5,3,2,1,12,0,11,10,9,8,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 335
theorem pay5_0331 : Group ([[8,7,5,3,2,1,13,0,12,11,10,9,4,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 183
theorem pay5_0332 : Group ([[7,6,4,3,2,1,12,0,11,10,9,8,5]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[7,6,4,3,2,1,12,0,11,10,9,8,5],
    [8,7,5,3,2,1,13,0,12,11,10,9,6,4],
    [9,8,5,3,2,1,14,0,13,12,11,10,6,4,7],
    [8,7,4,3,2,1,13,0,12,11,10,9,6,5],
    [9,8,4,3,2,1,14,0,13,12,11,10,6,5,7],
    [8,7,4,3,2,1,13,0,12,11,10,9,5,6],
    [7,6,4,3,2,1,13,0,12,11,10,8,5,9],
    [8,7,4,3,2,1,14,0,13,12,11,9,5,10,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 320
theorem pay5_0333 : Group ([[7,6,4,3,2,1,12,0,11,10,9,8,5],
    [8,7,5,3,2,1,13,0,12,11,10,9,6,4],
    [9,8,5,3,2,1,14,0,13,12,11,10,6,4,7],
    [8,7,4,3,2,1,13,0,12,11,10,9,6,5],
    [9,8,4,3,2,1,14,0,13,12,11,10,6,5,7],
    [8,7,4,3,2,1,13,0,12,11,10,9,5,6],
    [7,6,4,3,2,1,13,0,12,11,10,8,5,9],
    [8,7,4,3,2,1,14,0,13,12,11,9,5,10,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 127
theorem pay5_0334 : Group ([[6,5,4,3,2,1,12,0,11,10,9,7,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 335
theorem pay5_0335 : Group ([[7,6,4,3,2,1,13,0,12,11,10,8,9,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
