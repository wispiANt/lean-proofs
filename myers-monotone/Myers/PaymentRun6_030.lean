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

-- Estimated work 166
theorem pay6_0180 : Group ([[8,7,6,4,3,2,1,15,0,14,13,12,11,10,5,9]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 397
theorem pay6_0181 : Group ([[8,7,5,4,3,2,1,15,0,14,13,12,11,10,6,9]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 395
theorem pay6_0182 : Group ([[8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 395
theorem pay6_0183 : Group ([[7,6,5,4,3,2,1,15,0,14,13,12,11,10,9,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 418
theorem pay6_0184 : Group ([[7,6,5,4,3,2,1,15,0,14,13,12,11,9,10,8],
    [7,6,5,3,2,1,0,14,13,12,11,10,9,4,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 283
theorem pay6_0185 : Group ([[7,6,4,3,2,1,0,14,13,12,11,10,9,5,8]] : List (List ℕ)) (Word.level 6 7 (Word.maxSize 6 8) 8 (Word.listed [[7,6,4,3,2,1,0,14,13,12,11,10,9,5,8],
    [8,7,5,4,3,2,1,15,14,0,13,12,11,10,6,9],
    [9,8,5,4,3,2,1,16,15,0,14,13,12,11,7,6,10],
    [9,8,5,4,3,2,1,16,15,0,14,13,12,11,6,10,7],
    [9,7,5,4,3,2,1,16,15,0,14,13,12,11,6,10,8],
    [8,7,5,4,3,2,1,16,15,0,14,13,12,11,6,10,9],
    [8,7,5,4,3,2,1,16,15,0,14,13,12,10,6,11,9],
    [8,7,5,4,3,2,1,15,14,13,0,12,11,10,6,9],
    [9,8,5,4,3,2,1,16,15,14,0,13,12,11,6,10,7],
    [9,7,5,4,3,2,1,16,15,14,0,13,12,11,6,10,8],
    [8,7,5,4,3,2,1,16,15,14,0,13,12,11,6,10,9],
    [8,7,4,3,2,1,0,15,14,13,12,11,10,5,9,6],
    [8,6,4,3,2,1,0,15,14,13,12,11,10,5,9,7],
    [7,6,4,3,2,1,0,15,14,13,12,11,10,5,9,8],
    [7,6,4,3,2,1,0,15,14,13,12,11,10,5,8,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
