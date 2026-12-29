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

-- Estimated work 416
theorem pay5_0354 : ((Word.positions 6 [5,4,3,2,1,0,11,10,9,8,6,7]).take 8).all (Word.firstInsertion 5 14 6 (terminal 5) [5,4,3,2,1,0,11,10,9,8,6,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 100
theorem pay5_0355 : ((Word.positions 6 [5,4,3,2,1,0,11,10,9,8,6,7]).drop 8).all (Word.firstInsertion 5 14 6 (terminal 5) [5,4,3,2,1,0,11,10,9,8,6,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0356 : Word.endCheck 5 14 6 (Word.listed [[7,6,4,3,2,1,13,12,0,11,10,8,9,5],
    [8,7,5,3,2,1,14,13,0,12,11,9,10,4,6],
    [8,7,4,3,2,1,14,13,0,12,11,9,10,5,6],
    [8,6,4,3,2,1,14,13,0,12,11,9,10,5,7],
    [7,6,4,3,2,1,14,13,0,12,11,9,10,5,8],
    [8,6,4,3,2,1,14,13,12,0,11,9,10,5,7],
    [7,6,4,3,2,1,14,13,12,0,11,9,10,5,8],
    [7,6,4,2,1,0,13,12,11,10,8,9,3,5],
    [7,6,3,2,1,0,13,12,11,10,8,9,4,5],
    [7,5,3,2,1,0,13,12,11,10,8,9,4,6],
    [6,5,3,2,1,0,13,12,11,10,8,9,4,7],
    [6,5,3,2,1,0,13,12,11,10,7,9,4,8]]) [6,5,3,2,1,0,12,11,10,9,7,8,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 416
theorem pay5_0357 : ((Word.positions 6 [6,5,3,2,1,0,12,11,10,9,7,8,4]).take 8).all (Word.firstInsertion 5 14 6 (Word.listed [[7,6,4,3,2,1,13,12,0,11,10,8,9,5],
    [8,7,5,3,2,1,14,13,0,12,11,9,10,4,6],
    [8,7,4,3,2,1,14,13,0,12,11,9,10,5,6],
    [8,6,4,3,2,1,14,13,0,12,11,9,10,5,7],
    [7,6,4,3,2,1,14,13,0,12,11,9,10,5,8],
    [8,6,4,3,2,1,14,13,12,0,11,9,10,5,7],
    [7,6,4,3,2,1,14,13,12,0,11,9,10,5,8],
    [7,6,4,2,1,0,13,12,11,10,8,9,3,5],
    [7,6,3,2,1,0,13,12,11,10,8,9,4,5],
    [7,5,3,2,1,0,13,12,11,10,8,9,4,6],
    [6,5,3,2,1,0,13,12,11,10,8,9,4,7],
    [6,5,3,2,1,0,13,12,11,10,7,9,4,8]]) [6,5,3,2,1,0,12,11,10,9,7,8,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 102
theorem pay5_0358 : ((Word.positions 6 [6,5,3,2,1,0,12,11,10,9,7,8,4]).drop 8).all (Word.firstInsertion 5 14 6 (Word.listed [[7,6,4,3,2,1,13,12,0,11,10,8,9,5],
    [8,7,5,3,2,1,14,13,0,12,11,9,10,4,6],
    [8,7,4,3,2,1,14,13,0,12,11,9,10,5,6],
    [8,6,4,3,2,1,14,13,0,12,11,9,10,5,7],
    [7,6,4,3,2,1,14,13,0,12,11,9,10,5,8],
    [8,6,4,3,2,1,14,13,12,0,11,9,10,5,7],
    [7,6,4,3,2,1,14,13,12,0,11,9,10,5,8],
    [7,6,4,2,1,0,13,12,11,10,8,9,3,5],
    [7,6,3,2,1,0,13,12,11,10,8,9,4,5],
    [7,5,3,2,1,0,13,12,11,10,8,9,4,6],
    [6,5,3,2,1,0,13,12,11,10,8,9,4,7],
    [6,5,3,2,1,0,13,12,11,10,7,9,4,8]]) [6,5,3,2,1,0,12,11,10,9,7,8,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay5_0359 : Group ([[7,6,4,3,2,1,13,12,0,11,10,8,9,5],
    [8,7,5,3,2,1,14,13,0,12,11,9,10,4,6],
    [8,7,4,3,2,1,14,13,0,12,11,9,10,5,6],
    [8,6,4,3,2,1,14,13,0,12,11,9,10,5,7],
    [7,6,4,3,2,1,14,13,0,12,11,9,10,5,8],
    [8,6,4,3,2,1,14,13,12,0,11,9,10,5,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
