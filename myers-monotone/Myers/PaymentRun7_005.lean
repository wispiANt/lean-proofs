module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 103
theorem pay7_0030 : Group ([[7,5,4,3,2,1,0,13,12,11,10,9,8,6]] : List (List ℕ)) (Word.level 7 6 (Word.maxSize 7 7) 3 (Word.listed [[7,5,4,3,2,1,0,13,12,11,10,9,8,6],
    [8,6,5,4,3,2,1,0,14,13,12,11,10,9,7],
    [8,6,5,4,3,2,1,14,0,13,12,11,10,9,7],
    [8,6,4,3,2,1,0,14,13,12,11,10,9,5,7],
    [8,5,4,3,2,1,0,14,13,12,11,10,9,6,7],
    [7,5,4,3,2,1,0,14,13,12,11,10,9,6,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 413
theorem pay7_0031 : Group ([[7,5,4,3,2,1,0,13,12,11,10,9,8,6]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 374
theorem pay7_0032 : Group ([[8,6,5,4,3,2,1,0,14,13,12,11,10,9,7]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 392
theorem pay7_0033 : Group ([[8,6,5,4,3,2,1,14,0,13,12,11,10,9,7],
    [8,6,4,3,2,1,0,14,13,12,11,10,9,5,7]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 218
theorem pay7_0034 : Group ([[8,5,4,3,2,1,0,14,13,12,11,10,9,6,7]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 243
theorem pay7_0035 : Group ([[7,5,4,3,2,1,0,14,13,12,11,10,9,6,8]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
