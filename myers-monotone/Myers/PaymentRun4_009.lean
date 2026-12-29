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

-- Estimated work 389
theorem pay4_0054 : (((Word.positions 5 [6,3,2,1,9,0,8,7,4,5]).drop 2).take 7).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,9,0,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 369
theorem pay4_0055 : (((Word.positions 5 [6,3,2,1,9,0,8,7,4,5]).drop 2).drop 7).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,9,0,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 281
theorem pay4_0056 : Group ([[5,3,2,1,9,0,8,7,4,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 300
theorem pay4_0057 : Group ([[6,3,2,1,10,0,9,8,5,7,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 334
theorem pay4_0058 : Group ([[6,3,2,1,10,0,9,8,4,7,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 401
theorem pay4_0059 : Group ([[5,3,2,1,10,0,9,8,4,7,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
