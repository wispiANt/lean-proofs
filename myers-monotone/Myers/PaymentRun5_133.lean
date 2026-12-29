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

-- Estimated work 333
theorem pay5_0798 : Group ([[6,3,2,1,10,0,9,8,7,4,5]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[7,4,3,2,11,1,0,10,9,8,5,6],
    [8,5,4,2,12,1,0,11,10,9,6,3,7],
    [8,5,3,2,12,1,0,11,10,9,6,4,7],
    [7,4,3,2,12,1,0,11,10,8,5,9,6],
    [7,4,3,2,11,1,10,0,9,8,5,6],
    [8,5,3,2,12,1,11,0,10,9,6,4,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay5_0799 : Word.endCheck 5 14 6 (terminal 5) [7,4,3,2,11,1,0,10,9,8,5,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 296
theorem pay5_0800 : ((Word.positions 6 [7,4,3,2,11,1,0,10,9,8,5,6]).take 2).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,11,1,0,10,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 420
theorem pay5_0801 : (((Word.positions 6 [7,4,3,2,11,1,0,10,9,8,5,6]).drop 2).take 9).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,11,1,0,10,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 205
theorem pay5_0802 : (((Word.positions 6 [7,4,3,2,11,1,0,10,9,8,5,6]).drop 2).drop 9).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,11,1,0,10,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 149
theorem pay5_0803 : Group ([[8,5,4,2,12,1,0,11,10,9,6,3,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
