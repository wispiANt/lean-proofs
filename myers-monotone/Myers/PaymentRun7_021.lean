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
theorem pay7_0126 : Word.endCheck 7 3 6 (Word.listed []) [5,4,3,2,1,11,0,10,9,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 403
theorem pay7_0127 : ((Word.positions 6 [5,4,3,2,1,11,0,10,9,8,7,6]).take 9).all (Word.firstInsertion 7 3 6 (Word.listed []) [5,4,3,2,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 85
theorem pay7_0128 : ((Word.positions 6 [5,4,3,2,1,11,0,10,9,8,7,6]).drop 9).all (Word.firstInsertion 7 3 6 (Word.listed []) [5,4,3,2,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 167
theorem pay7_0129 : Group ([[6,5,3,2,1,12,0,11,10,9,8,4,7]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 349
theorem pay7_0130 : Group ([[6,4,3,2,1,12,0,11,10,9,8,7,5]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 345
theorem pay7_0131 : Group ([[5,4,3,2,1,12,0,11,10,9,8,7,6]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
