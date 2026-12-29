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

-- Estimated work 371
theorem pay5_0036 : ((Word.positions 5 [6,3,2,1,9,0,8,7,4,5]).take 9).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,9,0,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 180
theorem pay5_0037 : ((Word.positions 5 [6,3,2,1,9,0,8,7,4,5]).drop 9).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,9,0,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 285
theorem pay5_0038 : Group ([[5,3,2,1,9,0,8,7,4,6],
    [6,3,2,1,10,0,9,8,5,7,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 312
theorem pay5_0039 : Group ([[6,3,2,1,10,0,9,8,4,7,5],
    [5,3,2,1,10,0,9,8,4,7,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 196
theorem pay5_0040 : Group ([[6,4,2,1,9,0,8,7,3,5],
    [5,3,2,0,8,7,6,1,4],
    [5,3,1,0,8,7,6,2,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 347
theorem pay5_0041 : Group ([[5,2,1,0,8,7,6,3,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
