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

-- Estimated work 391
theorem pay5_0288 : (((Word.positions 6 [7,4,3,2,1,11,10,0,9,8,5,6]).drop 4).take 9).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,1,11,10,0,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 110
theorem pay5_0289 : (((Word.positions 6 [7,4,3,2,1,11,10,0,9,8,5,6]).drop 4).drop 9).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,1,11,10,0,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 385
theorem pay5_0290 : Group ([[8,5,4,2,1,12,11,0,10,9,6,3,7],
    [8,5,3,2,1,12,11,0,10,9,6,4,7],
    [7,4,3,2,1,12,11,0,10,8,5,9,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0291 : Word.endCheck 5 14 6 (terminal 5) [7,4,3,2,1,11,10,9,0,8,5,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 390
theorem pay5_0292 : ((Word.positions 6 [7,4,3,2,1,11,10,9,0,8,5,6]).take 14).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,1,11,10,9,0,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 72
theorem pay5_0293 : ((Word.positions 6 [7,4,3,2,1,11,10,9,0,8,5,6]).drop 14).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,1,11,10,9,0,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

end Myers.Payment
