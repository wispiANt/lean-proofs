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

-- Estimated work 407
theorem pay6_0276 : ((Word.positions 7 [8,5,4,3,2,13,1,0,12,11,10,9,7,6]).take 12).all (Word.firstInsertion 6 8 7 (terminal 6) [8,5,4,3,2,13,1,0,12,11,10,9,7,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 104
theorem pay6_0277 : ((Word.positions 7 [8,5,4,3,2,13,1,0,12,11,10,9,7,6]).drop 12).all (Word.firstInsertion 6 8 7 (terminal 6) [8,5,4,3,2,13,1,0,12,11,10,9,7,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 353
theorem pay6_0278 : Group ([[7,5,4,2,1,12,0,11,10,9,8,3,6],
    [7,5,3,2,1,12,0,11,10,9,8,4,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 261
theorem pay6_0279 : Group ([[7,4,3,2,1,12,0,11,10,9,8,5,6]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[8,5,4,3,2,13,1,0,12,11,10,9,6,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0280 : Word.endCheck 6 8 7 (terminal 6) [8,5,4,3,2,13,1,0,12,11,10,9,6,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 395
theorem pay6_0281 : ((Word.positions 7 [8,5,4,3,2,13,1,0,12,11,10,9,6,7]).take 12).all (Word.firstInsertion 6 8 7 (terminal 6) [8,5,4,3,2,13,1,0,12,11,10,9,6,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

end Myers.Payment
