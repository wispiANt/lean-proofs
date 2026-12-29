module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentThin

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 1
theorem pay5_0024 : Word.endCheck 5 14 5 (Word.listed []) [6,3,2,1,0,9,8,7,4,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 414
theorem pay5_0025 : ((Word.positions 5 [6,3,2,1,0,9,8,7,4,5]).take 10).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,0,9,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 64
theorem pay5_0026 : ((Word.positions 5 [6,3,2,1,0,9,8,7,4,5]).drop 10).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,0,9,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 237
theorem pay5_0027 : Group ([[5,3,2,1,0,9,8,7,4,6],
    [6,3,2,1,0,10,9,8,5,7,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 273
theorem pay5_0028 : Group ([[6,3,2,1,0,10,9,8,4,7,5],
    [5,3,2,1,0,10,9,8,4,7,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 50
theorem pay5_0029 : Group ([[6,4,2,1,0,9,8,7,3,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
