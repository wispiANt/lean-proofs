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

-- Estimated work 1
theorem pay6_0294 : Word.endCheck 6 8 7 (Word.listed [[9,6,5,4,3,15,2,1,0,14,13,12,11,10,8,7]]) [7,5,4,3,2,13,1,0,12,11,10,9,8,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 402
theorem pay6_0295 : ((Word.positions 7 [7,5,4,3,2,13,1,0,12,11,10,9,8,6]).take 8).all (Word.firstInsertion 6 8 7 (Word.listed [[9,6,5,4,3,15,2,1,0,14,13,12,11,10,8,7]]) [7,5,4,3,2,13,1,0,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 116
theorem pay6_0296 : ((Word.positions 7 [7,5,4,3,2,13,1,0,12,11,10,9,8,6]).drop 8).all (Word.firstInsertion 6 8 7 (Word.listed [[9,6,5,4,3,15,2,1,0,14,13,12,11,10,8,7]]) [7,5,4,3,2,13,1,0,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 40
theorem pay6_0297 : Group ([[9,6,5,4,3,15,2,1,0,14,13,12,11,10,8,7]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 308
theorem pay6_0298 : Group ([[8,6,5,3,2,14,1,0,13,12,11,10,9,4,7],
    [8,6,4,3,2,14,1,0,13,12,11,10,9,5,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 314
theorem pay6_0299 : Group ([[8,5,4,3,2,14,1,0,13,12,11,10,9,6,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
