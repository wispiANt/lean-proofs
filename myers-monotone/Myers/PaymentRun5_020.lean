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

-- Estimated work 275
theorem pay5_0120 : Group ([[8,5,4,2,1,0,12,11,10,9,6,3,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 315
theorem pay5_0121 : Group ([[7,5,4,2,1,0,12,11,10,9,6,3,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0122 : Word.endCheck 5 14 6 (Word.listed [[9,7,4,3,2,1,13,12,0,11,10,8,6,5],
    [9,7,4,3,2,1,13,12,0,11,10,8,5,6],
    [9,7,4,3,2,1,13,12,11,0,10,8,5,6]]) [7,5,3,2,1,0,11,10,9,8,6,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 420
theorem pay5_0123 : ((Word.positions 6 [7,5,3,2,1,0,11,10,9,8,6,4]).take 11).all (Word.firstInsertion 5 14 6 (Word.listed [[9,7,4,3,2,1,13,12,0,11,10,8,6,5],
    [9,7,4,3,2,1,13,12,0,11,10,8,5,6],
    [9,7,4,3,2,1,13,12,11,0,10,8,5,6]]) [7,5,3,2,1,0,11,10,9,8,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 2
theorem pay5_0124 : ((Word.positions 6 [7,5,3,2,1,0,11,10,9,8,6,4]).drop 11).all (Word.firstInsertion 5 14 6 (Word.listed [[9,7,4,3,2,1,13,12,0,11,10,8,6,5],
    [9,7,4,3,2,1,13,12,0,11,10,8,5,6],
    [9,7,4,3,2,1,13,12,11,0,10,8,5,6]]) [7,5,3,2,1,0,11,10,9,8,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 120
theorem pay5_0125 : Group ([[9,7,4,3,2,1,13,12,0,11,10,8,6,5],
    [9,7,4,3,2,1,13,12,0,11,10,8,5,6],
    [9,7,4,3,2,1,13,12,11,0,10,8,5,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
