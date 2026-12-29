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

-- Estimated work 52
theorem pay5_0948 : ((Word.positions 6 [6,4,3,2,12,1,11,0,10,9,8,7,5]).drop 14).all (Word.firstInsertion 5 14 6 (Word.listed [[7,5,4,3,13,2,12,1,0,11,10,9,8,6],
    [8,6,5,3,14,2,13,1,0,12,11,10,9,4,7],
    [8,6,4,3,14,2,13,1,0,12,11,10,9,5,7],
    [8,5,4,3,14,2,13,1,0,12,11,10,9,6,7],
    [7,5,4,3,14,2,13,1,0,12,11,10,9,6,8],
    [7,5,4,3,14,2,13,1,0,12,11,10,8,9,6],
    [7,5,3,2,13,1,12,0,11,10,9,8,4,6],
    [7,4,3,2,13,1,12,0,11,10,9,8,5,6],
    [6,4,3,2,13,1,12,0,11,10,9,8,5,7]]) [6,4,3,2,12,1,11,0,10,9,8,7,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 360
theorem pay5_0949 : Group ([[7,5,4,3,13,2,12,1,0,11,10,9,8,6],
    [8,6,5,3,14,2,13,1,0,12,11,10,9,4,7],
    [8,6,4,3,14,2,13,1,0,12,11,10,9,5,7],
    [8,5,4,3,14,2,13,1,0,12,11,10,9,6,7],
    [7,5,4,3,14,2,13,1,0,12,11,10,9,6,8],
    [7,5,4,3,14,2,13,1,0,12,11,10,8,9,6],
    [7,5,3,2,13,1,12,0,11,10,9,8,4,6],
    [7,4,3,2,13,1,12,0,11,10,9,8,5,6],
    [6,4,3,2,13,1,12,0,11,10,9,8,5,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0950 : Word.endCheck 5 14 6 (Word.listed [[6,5,4,3,13,2,12,1,0,11,10,9,8,7],
    [7,6,5,3,14,2,13,1,0,12,11,10,9,4,8],
    [7,6,4,3,14,2,13,1,0,12,11,10,9,5,8],
    [7,5,4,3,14,2,13,1,0,12,11,10,9,8,6],
    [6,5,4,3,14,2,13,1,0,12,11,10,9,8,7],
    [6,5,4,3,14,2,13,1,0,12,11,10,8,9,7],
    [6,5,3,2,13,1,12,0,11,10,9,8,4,7]]) [5,4,3,2,12,1,11,0,10,9,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 419
theorem pay5_0951 : ((Word.positions 6 [5,4,3,2,12,1,11,0,10,9,8,7,6]).take 16).all (Word.firstInsertion 5 14 6 (Word.listed [[6,5,4,3,13,2,12,1,0,11,10,9,8,7],
    [7,6,5,3,14,2,13,1,0,12,11,10,9,4,8],
    [7,6,4,3,14,2,13,1,0,12,11,10,9,5,8],
    [7,5,4,3,14,2,13,1,0,12,11,10,9,8,6],
    [6,5,4,3,14,2,13,1,0,12,11,10,9,8,7],
    [6,5,4,3,14,2,13,1,0,12,11,10,8,9,7],
    [6,5,3,2,13,1,12,0,11,10,9,8,4,7]]) [5,4,3,2,12,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 37
theorem pay5_0952 : ((Word.positions 6 [5,4,3,2,12,1,11,0,10,9,8,7,6]).drop 16).all (Word.firstInsertion 5 14 6 (Word.listed [[6,5,4,3,13,2,12,1,0,11,10,9,8,7],
    [7,6,5,3,14,2,13,1,0,12,11,10,9,4,8],
    [7,6,4,3,14,2,13,1,0,12,11,10,9,5,8],
    [7,5,4,3,14,2,13,1,0,12,11,10,9,8,6],
    [6,5,4,3,14,2,13,1,0,12,11,10,9,8,7],
    [6,5,4,3,14,2,13,1,0,12,11,10,8,9,7],
    [6,5,3,2,13,1,12,0,11,10,9,8,4,7]]) [5,4,3,2,12,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 280
theorem pay5_0953 : Group ([[6,5,4,3,13,2,12,1,0,11,10,9,8,7],
    [7,6,5,3,14,2,13,1,0,12,11,10,9,4,8],
    [7,6,4,3,14,2,13,1,0,12,11,10,9,5,8],
    [7,5,4,3,14,2,13,1,0,12,11,10,9,8,6],
    [6,5,4,3,14,2,13,1,0,12,11,10,9,8,7],
    [6,5,4,3,14,2,13,1,0,12,11,10,8,9,7],
    [6,5,3,2,13,1,12,0,11,10,9,8,4,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
