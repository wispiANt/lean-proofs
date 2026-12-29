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

-- Estimated work 109
theorem pay7_0078 : Group ([[7,6,5,4,3,2,1,14,0,13,12,11,10,9,8]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 64
theorem pay7_0079 : Group ([[8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 7 7 (Word.maxSize 7 8) 3 (Word.listed [[8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7],
    [9,7,5,4,3,2,1,16,0,15,14,13,12,11,10,6,8],
    [9,6,5,4,3,2,1,16,0,15,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,7,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay7_0080 : Word.endCheck 7 3 8 (Word.listed [[10,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,9,8]]) [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 387
theorem pay7_0081 : ((Word.positions 8 [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]).take 3).all (Word.firstInsertion 7 3 8 (Word.listed [[10,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,9,8]]) [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 274
theorem pay7_0082 : ((Word.positions 8 [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]).drop 3).all (Word.firstInsertion 7 3 8 (Word.listed [[10,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,9,8]]) [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 40
theorem pay7_0083 : Group ([[10,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,9,8]] : List (List ℕ)) (run 7 3 9 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

end Myers.Payment
