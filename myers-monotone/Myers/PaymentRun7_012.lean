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

-- Estimated work 306
theorem pay7_0072 : Group ([[8,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,9]] : List (List ℕ)) (run 7 3 8 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 288
theorem pay7_0073 : Group ([[8,7,5,4,3,2,1,0,16,15,14,13,12,11,10,6,9]] : List (List ℕ)) (run 7 3 8 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 342
theorem pay7_0074 : Group ([[8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 7 8 (Word.maxSize 7 9) 3 (Word.listed [[9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8],
    [10,8,7,5,4,3,2,1,18,17,0,16,15,14,13,12,11,6,9],
    [10,8,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,10],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,10,11,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay7_0075 : Group ([[9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8],
    [10,8,7,5,4,3,2,1,18,17,0,16,15,14,13,12,11,6,9],
    [10,8,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,10],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,10,11,8]] : List (List ℕ)) (run 7 3 9 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 338
theorem pay7_0076 : Group ([[7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,9,8]] : List (List ℕ)) (Word.level 7 8 (Word.maxSize 7 9) 3 (Word.listed [[8,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,9],
    [9,8,7,5,4,3,2,1,18,17,0,16,15,14,13,12,11,6,10],
    [9,8,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,10,9],
    [8,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,10,11,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay7_0077 : Group ([[8,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,9],
    [9,8,7,5,4,3,2,1,18,17,0,16,15,14,13,12,11,6,10],
    [9,8,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,10,9],
    [8,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,10,11,9]] : List (List ℕ)) (run 7 3 9 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

end Myers.Payment
