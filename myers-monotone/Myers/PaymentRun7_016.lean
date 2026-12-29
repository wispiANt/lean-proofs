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

-- Estimated work 404
theorem pay7_0096 : Group ([[7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,8]] : List (List ℕ)) (Word.level 7 8 (Word.maxSize 7 9) 3 (Word.listed [[8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9],
    [9,8,7,5,4,3,2,18,1,0,17,16,15,14,13,12,11,6,10],
    [9,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,9],
    [8,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,10,11,9],
    [8,7,6,5,4,3,2,17,1,16,0,15,14,13,12,11,10,9],
    [9,8,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,10,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 400
theorem pay7_0097 : Group ([[8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9],
    [9,8,7,5,4,3,2,18,1,0,17,16,15,14,13,12,11,6,10],
    [9,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,9],
    [8,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,10,11,9],
    [8,7,6,5,4,3,2,17,1,16,0,15,14,13,12,11,10,9],
    [9,8,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,10,9]] : List (List ℕ)) (run 7 3 9 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 176
theorem pay7_0098 : Group ([[7,6,4,3,2,1,0,14,13,12,11,10,9,5,8]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 297
theorem pay7_0099 : Group ([[7,5,4,3,2,1,0,14,13,12,11,10,9,8,6]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 294
theorem pay7_0100 : Group ([[6,5,4,3,2,1,0,14,13,12,11,10,9,8,7]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 129
theorem pay7_0101 : Group ([[6,5,4,3,2,1,12,0,11,10,9,8,7]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
