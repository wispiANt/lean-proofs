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

-- Estimated work 1
theorem pay5_0810 : Word.endCheck 5 14 6 (terminal 5) [6,4,3,2,11,1,0,10,9,8,5,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 410
theorem pay5_0811 : ((Word.positions 6 [6,4,3,2,11,1,0,10,9,8,5,7]).take 11).all (Word.firstInsertion 5 14 6 (terminal 5) [6,4,3,2,11,1,0,10,9,8,5,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 36
theorem pay5_0812 : ((Word.positions 6 [6,4,3,2,11,1,0,10,9,8,5,7]).drop 11).all (Word.firstInsertion 5 14 6 (terminal 5) [6,4,3,2,11,1,0,10,9,8,5,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 174
theorem pay5_0813 : Group ([[7,5,4,2,12,1,0,11,10,9,6,3,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 261
theorem pay5_0814 : Group ([[7,5,3,2,12,1,0,11,10,9,6,4,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 336
theorem pay5_0815 : Group ([[7,4,3,2,12,1,0,11,10,9,6,8,5]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,5,3,2,13,1,0,12,11,10,7,9,4,6],
    [8,4,3,2,13,1,0,12,11,10,7,9,5,6],
    [8,4,3,2,13,1,0,12,11,10,6,9,5,7],
    [7,4,3,2,13,1,0,12,11,10,6,9,5,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
