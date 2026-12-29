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
theorem pay5_0060 : Word.endCheck 5 14 6 (Word.listed [[9,5,4,3,2,13,12,1,0,11,10,8,7,6],
    [9,5,4,3,2,13,12,1,0,11,10,8,6,7]]) [7,4,3,2,1,11,10,0,9,8,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 407
theorem pay5_0061 : ((Word.positions 6 [7,4,3,2,1,11,10,0,9,8,6,5]).take 4).all (Word.firstInsertion 5 14 6 (Word.listed [[9,5,4,3,2,13,12,1,0,11,10,8,7,6],
    [9,5,4,3,2,13,12,1,0,11,10,8,6,7]]) [7,4,3,2,1,11,10,0,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 399
theorem pay5_0062 : ((Word.positions 6 [7,4,3,2,1,11,10,0,9,8,6,5]).drop 4).all (Word.firstInsertion 5 14 6 (Word.listed [[9,5,4,3,2,13,12,1,0,11,10,8,7,6],
    [9,5,4,3,2,13,12,1,0,11,10,8,6,7]]) [7,4,3,2,1,11,10,0,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay5_0063 : Group ([[9,5,4,3,2,13,12,1,0,11,10,8,7,6],
    [9,5,4,3,2,13,12,1,0,11,10,8,6,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 109
theorem pay5_0064 : Group ([[7,4,3,2,1,12,11,0,10,8,6,9,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0065 : Word.endCheck 5 14 6 (terminal 5) [7,4,3,2,1,11,10,9,0,8,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

end Myers.Payment
