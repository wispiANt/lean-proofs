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

-- Estimated work 334
theorem pay7_0054 : Group ([[9,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7,8]] : List (List ℕ)) (run 7 3 8 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 331
theorem pay7_0055 : Group ([[8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7,9]] : List (List ℕ)) (Word.level 7 8 (Word.maxSize 7 9) 3 (Word.listed [[9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,8,10],
    [10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,9,11,8],
    [10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,8,11,9],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,8,11,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 160
theorem pay7_0056 : Group ([[9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,8,10],
    [10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,9,11,8],
    [10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,8,11,9],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,8,11,10]] : List (List ℕ)) (run 7 3 9 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 106
theorem pay7_0057 : Group ([[7,6,5,4,3,2,1,0,15,14,13,12,11,10,9,8]] : List (List ℕ)) (Word.level 7 7 (Word.maxSize 7 8) 3 (Word.listed [[7,6,5,4,3,2,1,0,15,14,13,12,11,10,9,8],
    [8,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,9],
    [9,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9],
    [8,7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9],
    [9,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,9],
    [8,7,5,4,3,2,1,0,16,15,14,13,12,11,10,6,9],
    [8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,9,7],
    [7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,9,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay7_0058 : Word.endCheck 7 3 8 (Word.listed [[9,8,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,7],
    [10,9,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,8]]) [7,6,5,4,3,2,1,0,15,14,13,12,11,10,9,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 400
theorem pay7_0059 : ((Word.positions 8 [7,6,5,4,3,2,1,0,15,14,13,12,11,10,9,8]).take 9).all (Word.firstInsertion 7 3 8 (Word.listed [[9,8,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,7],
    [10,9,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,8]]) [7,6,5,4,3,2,1,0,15,14,13,12,11,10,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
