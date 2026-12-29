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

-- Estimated work 63
theorem pay7_0102 : Group ([[7,5,4,3,2,1,13,0,12,11,10,9,8,6]] : List (List ℕ)) (Word.level 7 6 (Word.maxSize 7 7) 3 (Word.listed [[7,5,4,3,2,1,13,0,12,11,10,9,8,6],
    [8,6,4,3,2,1,14,0,13,12,11,10,9,5,7],
    [8,5,4,3,2,1,14,0,13,12,11,10,9,6,7],
    [7,5,4,3,2,1,14,0,13,12,11,10,9,6,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay7_0103 : Word.endCheck 7 3 7 (Word.listed []) [7,5,4,3,2,1,13,0,12,11,10,9,8,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 408
theorem pay7_0104 : ((Word.positions 7 [7,5,4,3,2,1,13,0,12,11,10,9,8,6]).take 9).all (Word.firstInsertion 7 3 7 (Word.listed []) [7,5,4,3,2,1,13,0,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 84
theorem pay7_0105 : ((Word.positions 7 [7,5,4,3,2,1,13,0,12,11,10,9,8,6]).drop 9).all (Word.firstInsertion 7 3 7 (Word.listed []) [7,5,4,3,2,1,13,0,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 188
theorem pay7_0106 : Group ([[8,6,4,3,2,1,14,0,13,12,11,10,9,5,7]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 252
theorem pay7_0107 : Group ([[8,5,4,3,2,1,14,0,13,12,11,10,9,6,7]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
