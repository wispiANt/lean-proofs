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

-- Estimated work 200
theorem pay6_0072 : Group ([[9,6,4,3,2,1,14,0,13,12,11,10,8,5,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 397
theorem pay6_0073 : Group ([[9,6,4,3,2,1,14,0,13,12,11,10,7,5,8],
    [8,6,4,3,2,1,14,0,13,12,11,10,7,5,9]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0074 : Word.endCheck 6 8 7 (Word.listed [[10,6,5,4,3,2,15,1,0,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,15,1,0,14,13,12,11,9,7,8]]) [8,5,4,3,2,1,13,0,12,11,10,9,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 320
theorem pay6_0075 : ((Word.positions 7 [8,5,4,3,2,1,13,0,12,11,10,9,7,6]).take 2).all (Word.firstInsertion 6 8 7 (Word.listed [[10,6,5,4,3,2,15,1,0,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,15,1,0,14,13,12,11,9,7,8]]) [8,5,4,3,2,1,13,0,12,11,10,9,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 384
theorem pay6_0076 : (((Word.positions 7 [8,5,4,3,2,1,13,0,12,11,10,9,7,6]).drop 2).take 10).all (Word.firstInsertion 6 8 7 (Word.listed [[10,6,5,4,3,2,15,1,0,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,15,1,0,14,13,12,11,9,7,8]]) [8,5,4,3,2,1,13,0,12,11,10,9,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 116
theorem pay6_0077 : (((Word.positions 7 [8,5,4,3,2,1,13,0,12,11,10,9,7,6]).drop 2).drop 10).all (Word.firstInsertion 6 8 7 (Word.listed [[10,6,5,4,3,2,15,1,0,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,15,1,0,14,13,12,11,9,7,8]]) [8,5,4,3,2,1,13,0,12,11,10,9,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
