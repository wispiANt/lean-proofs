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

-- Estimated work 294
theorem pay5_0018 : Group ([[7,4,3,2,1,0,10,9,8,5,6],
    [6,4,3,2,1,0,10,9,8,5,7],
    [7,4,3,2,1,0,11,10,9,6,8,5],
    [7,5,3,2,1,10,0,9,8,6,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 316
theorem pay5_0019 : Group ([[7,4,3,2,1,10,0,9,8,6,5],
    [7,4,3,2,1,10,0,9,8,5,6],
    [6,4,3,2,1,10,0,9,8,5,7],
    [7,4,3,2,1,11,0,10,9,6,8,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0020 : Group ([[6,4,2,1,0,9,8,7,5,3],
    [7,4,2,1,0,10,9,8,6,3,5],
    [7,4,2,1,0,10,9,8,5,3,6],
    [6,4,2,1,0,10,9,8,5,3,7]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0021 : Word.endCheck 5 14 5 (Word.listed []) [6,3,2,1,0,9,8,7,5,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 392
theorem pay5_0022 : ((Word.positions 5 [6,3,2,1,0,9,8,7,5,4]).take 9).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,0,9,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 118
theorem pay5_0023 : ((Word.positions 5 [6,3,2,1,0,9,8,7,5,4]).drop 9).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,0,9,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
