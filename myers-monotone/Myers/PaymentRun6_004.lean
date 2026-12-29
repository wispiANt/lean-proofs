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

-- Estimated work 185
theorem pay6_0024 : Group ([[6,4,3,2,1,10,0,9,8,7,5]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[7,4,3,2,1,11,0,10,9,8,6,5],
    [7,4,3,2,1,11,0,10,9,8,5,6],
    [6,4,3,2,1,11,0,10,9,8,5,7],
    [7,4,3,2,1,12,0,11,10,9,6,8,5],
    [7,4,3,2,1,12,0,11,10,9,5,8,6],
    [6,4,3,2,1,12,0,11,10,9,5,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0025 : Word.endCheck 6 8 6 (Word.listed []) [7,4,3,2,1,11,0,10,9,8,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 383
theorem pay6_0026 : ((Word.positions 6 [7,4,3,2,1,11,0,10,9,8,6,5]).take 11).all (Word.firstInsertion 6 8 6 (Word.listed []) [7,4,3,2,1,11,0,10,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 93
theorem pay6_0027 : ((Word.positions 6 [7,4,3,2,1,11,0,10,9,8,6,5]).drop 11).all (Word.firstInsertion 6 8 6 (Word.listed []) [7,4,3,2,1,11,0,10,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0028 : Word.endCheck 6 8 6 (Word.listed []) [7,4,3,2,1,11,0,10,9,8,5,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 413
theorem pay6_0029 : ((Word.positions 6 [7,4,3,2,1,11,0,10,9,8,5,6]).take 12).all (Word.firstInsertion 6 8 6 (Word.listed []) [7,4,3,2,1,11,0,10,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
