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

-- Estimated work 160
theorem pay5_0816 : Group ([[8,5,3,2,13,1,0,12,11,10,7,9,4,6],
    [8,4,3,2,13,1,0,12,11,10,7,9,5,6],
    [8,4,3,2,13,1,0,12,11,10,6,9,5,7],
    [7,4,3,2,13,1,0,12,11,10,6,9,5,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 416
theorem pay5_0817 : Group ([[7,4,3,2,12,1,0,11,10,9,5,8,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0818 : Word.endCheck 5 14 6 (Word.listed [[7,5,3,2,13,1,0,12,11,10,6,9,4,8],
    [7,4,3,2,13,1,0,12,11,10,6,9,8,5],
    [7,4,3,2,13,1,0,12,11,10,5,9,8,6],
    [6,4,3,2,13,1,0,12,11,10,5,9,8,7]]) [6,4,3,2,12,1,0,11,10,9,5,8,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 407
theorem pay5_0819 : ((Word.positions 6 [6,4,3,2,12,1,0,11,10,9,5,8,7]).take 16).all (Word.firstInsertion 5 14 6 (Word.listed [[7,5,3,2,13,1,0,12,11,10,6,9,4,8],
    [7,4,3,2,13,1,0,12,11,10,6,9,8,5],
    [7,4,3,2,13,1,0,12,11,10,5,9,8,6],
    [6,4,3,2,13,1,0,12,11,10,5,9,8,7]]) [6,4,3,2,12,1,0,11,10,9,5,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 17
theorem pay5_0820 : ((Word.positions 6 [6,4,3,2,12,1,0,11,10,9,5,8,7]).drop 16).all (Word.firstInsertion 5 14 6 (Word.listed [[7,5,3,2,13,1,0,12,11,10,6,9,4,8],
    [7,4,3,2,13,1,0,12,11,10,6,9,8,5],
    [7,4,3,2,13,1,0,12,11,10,5,9,8,6],
    [6,4,3,2,13,1,0,12,11,10,5,9,8,7]]) [6,4,3,2,12,1,0,11,10,9,5,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 160
theorem pay5_0821 : Group ([[7,5,3,2,13,1,0,12,11,10,6,9,4,8],
    [7,4,3,2,13,1,0,12,11,10,6,9,8,5],
    [7,4,3,2,13,1,0,12,11,10,5,9,8,6],
    [6,4,3,2,13,1,0,12,11,10,5,9,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
