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

-- Estimated work 240
theorem pay6_0048 : Group ([[11,8,6,5,4,3,2,1,0,16,15,14,13,12,10,9,7],
    [11,7,6,5,4,3,2,1,0,16,15,14,13,12,10,9,8],
    [11,7,6,5,4,3,2,1,0,16,15,14,13,12,10,8,9],
    [11,8,6,5,4,3,2,1,16,0,15,14,13,12,10,9,7],
    [11,7,6,5,4,3,2,1,16,0,15,14,13,12,10,9,8],
    [11,7,6,5,4,3,2,1,16,0,15,14,13,12,10,8,9]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 280
theorem pay6_0049 : Group ([[10,7,5,4,3,2,1,0,15,14,13,12,11,9,8,6],
    [10,6,5,4,3,2,1,0,15,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,1,0,15,14,13,12,11,9,7,8],
    [10,6,5,4,3,2,1,0,15,14,13,12,11,8,7,9],
    [9,6,5,4,3,2,1,0,15,14,13,12,11,8,7,10],
    [10,6,5,4,3,2,1,0,16,15,14,13,12,9,8,11,7],
    [10,6,5,4,3,2,1,0,16,15,14,13,12,9,7,11,8]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 213
theorem pay6_0050 : Group ([[9,6,5,4,3,2,1,0,14,13,12,11,10,7,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 233
theorem pay6_0051 : Group ([[8,6,5,4,3,2,1,0,14,13,12,11,10,7,9]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 283
theorem pay6_0052 : Group ([[9,6,5,4,3,2,1,0,15,14,13,12,11,8,10,7],
    [9,7,5,4,3,2,1,14,0,13,12,11,10,8,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 155
theorem pay6_0053 : Group ([[9,6,5,4,3,2,1,14,0,13,12,11,10,8,7]] : List (List ℕ)) (Word.level 6 7 (Word.maxSize 6 8) 8 (Word.listed [[10,7,5,4,3,2,1,15,0,14,13,12,11,9,8,6],
    [10,6,5,4,3,2,1,15,0,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,1,15,0,14,13,12,11,9,7,8],
    [10,6,5,4,3,2,1,15,0,14,13,12,11,8,7,9],
    [9,6,5,4,3,2,1,15,0,14,13,12,11,8,7,10],
    [10,6,5,4,3,2,1,16,0,15,14,13,12,9,8,11,7],
    [10,6,5,4,3,2,1,16,0,15,14,13,12,9,7,11,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
