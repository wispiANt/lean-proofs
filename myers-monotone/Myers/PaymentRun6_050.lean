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

-- Estimated work 311
theorem pay6_0300 : Group ([[7,5,4,3,2,14,1,0,13,12,11,10,9,6,8]] : List (List ℕ)) (Word.level 6 7 (Word.maxSize 6 8) 8 (Word.listed [[8,6,5,4,3,15,2,1,0,14,13,12,11,10,7,9],
    [9,6,5,4,3,16,2,1,0,15,14,13,12,11,8,10,7],
    [9,6,5,4,3,16,2,1,0,15,14,13,12,11,7,10,8],
    [8,6,5,4,3,16,2,1,0,15,14,13,12,11,7,10,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 160
theorem pay6_0301 : Group ([[8,6,5,4,3,15,2,1,0,14,13,12,11,10,7,9],
    [9,6,5,4,3,16,2,1,0,15,14,13,12,11,8,10,7],
    [9,6,5,4,3,16,2,1,0,15,14,13,12,11,7,10,8],
    [8,6,5,4,3,16,2,1,0,15,14,13,12,11,7,10,9]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 141
theorem pay6_0302 : Group ([[7,5,4,3,2,14,1,0,13,12,11,10,8,9,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 366
theorem pay6_0303 : Group ([[7,5,4,3,2,13,1,12,0,11,10,9,8,6],
    [8,6,4,3,2,14,1,13,0,12,11,10,9,5,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 271
theorem pay6_0304 : Group ([[8,5,4,3,2,14,1,13,0,12,11,10,9,6,7],
    [7,5,4,3,2,14,1,13,0,12,11,10,9,6,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 365
theorem pay6_0305 : Group ([[5,4,3,2,1,12,0,11,10,9,8,7,6]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[6,5,4,3,2,13,1,0,12,11,10,9,8,7],
    [7,6,5,3,2,14,1,0,13,12,11,10,9,4,8],
    [7,6,4,3,2,14,1,0,13,12,11,10,9,5,8],
    [7,5,4,3,2,14,1,0,13,12,11,10,9,8,6],
    [6,5,4,3,2,14,1,0,13,12,11,10,9,8,7],
    [6,5,4,3,2,14,1,0,13,12,11,10,8,9,7],
    [6,5,4,3,2,13,1,12,0,11,10,9,8,7],
    [7,6,4,3,2,14,1,13,0,12,11,10,9,5,8],
    [7,5,4,3,2,14,1,13,0,12,11,10,9,8,6],
    [6,5,4,3,2,14,1,13,0,12,11,10,9,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
