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

-- Estimated work 382
theorem pay7_0090 : ((Word.positions 8 [7,6,5,4,3,2,1,15,0,14,13,12,11,10,9,8]).take 3).all (Word.firstInsertion 7 3 8 (Word.listed [[9,8,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,7],
    [10,9,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,8]]) [7,6,5,4,3,2,1,15,0,14,13,12,11,10,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 291
theorem pay7_0091 : ((Word.positions 8 [7,6,5,4,3,2,1,15,0,14,13,12,11,10,9,8]).drop 3).all (Word.firstInsertion 7 3 8 (Word.listed [[9,8,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,7],
    [10,9,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,8]]) [7,6,5,4,3,2,1,15,0,14,13,12,11,10,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay7_0092 : Group ([[9,8,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,7],
    [10,9,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,8]] : List (List ℕ)) (run 7 3 9 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 344
theorem pay7_0093 : Group ([[8,7,5,4,3,2,1,16,0,15,14,13,12,11,10,6,9]] : List (List ℕ)) (run 7 3 8 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 409
theorem pay7_0094 : Group ([[8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 7 8 (Word.maxSize 7 9) 3 (Word.listed [[9,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,8],
    [10,8,7,5,4,3,2,18,1,0,17,16,15,14,13,12,11,6,9],
    [10,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,10],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,10,11,8],
    [9,7,6,5,4,3,2,17,1,16,0,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,8,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 400
theorem pay7_0095 : Group ([[9,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,8],
    [10,8,7,5,4,3,2,18,1,0,17,16,15,14,13,12,11,6,9],
    [10,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,10],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,10,11,8],
    [9,7,6,5,4,3,2,17,1,16,0,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,18,1,17,0,16,15,14,13,12,11,8,10]] : List (List ℕ)) (run 7 3 9 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

end Myers.Payment
