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

-- Estimated work 398
theorem pay4_0036 : ((Word.positions 5 [6,3,2,1,0,9,8,7,4,5]).take 3).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,0,9,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 330
theorem pay4_0037 : (((Word.positions 5 [6,3,2,1,0,9,8,7,4,5]).drop 3).take 8).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,0,9,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 186
theorem pay4_0038 : (((Word.positions 5 [6,3,2,1,0,9,8,7,4,5]).drop 3).drop 8).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,0,9,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 221
theorem pay4_0039 : Group ([[5,3,2,1,0,9,8,7,4,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 247
theorem pay4_0040 : Group ([[6,3,2,1,0,10,9,8,5,7,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 283
theorem pay4_0041 : Group ([[6,3,2,1,0,10,9,8,4,7,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
