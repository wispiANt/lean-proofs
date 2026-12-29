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

-- Estimated work 257
theorem pay5_0030 : Group ([[5,3,2,1,8,0,7,6,4]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[6,4,2,1,9,0,8,7,5,3],
    [7,4,2,1,10,0,9,8,6,3,5],
    [7,4,2,1,10,0,9,8,5,3,6],
    [6,4,2,1,10,0,9,8,5,3,7],
    [6,3,2,1,9,0,8,7,5,4],
    [6,3,2,1,9,0,8,7,4,5],
    [5,3,2,1,9,0,8,7,4,6],
    [6,3,2,1,10,0,9,8,5,7,4],
    [6,3,2,1,10,0,9,8,4,7,5],
    [5,3,2,1,10,0,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 351
theorem pay5_0031 : Group ([[6,4,2,1,9,0,8,7,5,3],
    [7,4,2,1,10,0,9,8,6,3,5],
    [7,4,2,1,10,0,9,8,5,3,6],
    [6,4,2,1,10,0,9,8,5,3,7]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0032 : Word.endCheck 5 14 5 (Word.listed []) [6,3,2,1,9,0,8,7,5,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 403
theorem pay5_0033 : ((Word.positions 5 [6,3,2,1,9,0,8,7,5,4]).take 8).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,9,0,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 198
theorem pay5_0034 : ((Word.positions 5 [6,3,2,1,9,0,8,7,5,4]).drop 8).all (Word.firstInsertion 5 14 5 (Word.listed []) [6,3,2,1,9,0,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay5_0035 : Word.endCheck 5 14 5 (Word.listed []) [6,3,2,1,9,0,8,7,4,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
