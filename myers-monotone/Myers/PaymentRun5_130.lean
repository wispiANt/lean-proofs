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

-- Estimated work 178
theorem pay5_0780 : ((Word.positions 5 [5,3,2,1,9,0,8,7,6,4]).drop 6).all (Word.firstInsertion 5 14 5 (Word.listed [[8,5,4,2,12,1,0,11,10,9,7,3,6],
    [7,5,3,2,11,1,0,10,9,8,6,4],
    [8,5,3,2,12,1,0,11,10,9,7,4,6],
    [7,4,3,2,11,1,0,10,9,8,6,5],
    [7,4,3,2,12,1,0,11,10,8,6,9,5],
    [7,5,3,2,11,1,10,0,9,8,6,4],
    [8,5,3,2,12,1,11,0,10,9,7,4,6],
    [7,4,3,2,11,1,10,0,9,8,6,5]]) [5,3,2,1,9,0,8,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 394
theorem pay5_0781 : Group ([[8,5,4,2,12,1,0,11,10,9,7,3,6],
    [7,5,3,2,11,1,0,10,9,8,6,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 227
theorem pay5_0782 : Group ([[8,5,3,2,12,1,0,11,10,9,7,4,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0783 : Word.endCheck 5 14 6 (Word.listed [[9,6,4,3,13,2,1,0,12,11,10,8,7,5],
    [9,5,4,3,13,2,1,0,12,11,10,8,7,6],
    [9,5,4,3,13,2,1,0,12,11,10,8,6,7],
    [9,5,4,3,13,2,1,0,12,11,10,7,6,8],
    [8,5,4,3,13,2,1,0,12,11,10,7,6,9],
    [9,5,4,3,14,2,1,0,13,12,11,8,7,10,6],
    [9,5,4,3,14,2,1,0,13,12,11,8,6,10,7],
    [9,5,4,3,13,2,1,12,0,11,10,8,7,6],
    [9,5,4,3,13,2,1,12,0,11,10,8,6,7]]) [7,4,3,2,11,1,0,10,9,8,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 411
theorem pay5_0784 : ((Word.positions 6 [7,4,3,2,11,1,0,10,9,8,6,5]).take 3).all (Word.firstInsertion 5 14 6 (Word.listed [[9,6,4,3,13,2,1,0,12,11,10,8,7,5],
    [9,5,4,3,13,2,1,0,12,11,10,8,7,6],
    [9,5,4,3,13,2,1,0,12,11,10,8,6,7],
    [9,5,4,3,13,2,1,0,12,11,10,7,6,8],
    [8,5,4,3,13,2,1,0,12,11,10,7,6,9],
    [9,5,4,3,14,2,1,0,13,12,11,8,7,10,6],
    [9,5,4,3,14,2,1,0,13,12,11,8,6,10,7],
    [9,5,4,3,13,2,1,12,0,11,10,8,7,6],
    [9,5,4,3,13,2,1,12,0,11,10,8,6,7]]) [7,4,3,2,11,1,0,10,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 374
theorem pay5_0785 : (((Word.positions 6 [7,4,3,2,11,1,0,10,9,8,6,5]).drop 3).take 9).all (Word.firstInsertion 5 14 6 (Word.listed [[9,6,4,3,13,2,1,0,12,11,10,8,7,5],
    [9,5,4,3,13,2,1,0,12,11,10,8,7,6],
    [9,5,4,3,13,2,1,0,12,11,10,8,6,7],
    [9,5,4,3,13,2,1,0,12,11,10,7,6,8],
    [8,5,4,3,13,2,1,0,12,11,10,7,6,9],
    [9,5,4,3,14,2,1,0,13,12,11,8,7,10,6],
    [9,5,4,3,14,2,1,0,13,12,11,8,6,10,7],
    [9,5,4,3,13,2,1,12,0,11,10,8,7,6],
    [9,5,4,3,13,2,1,12,0,11,10,8,6,7]]) [7,4,3,2,11,1,0,10,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
