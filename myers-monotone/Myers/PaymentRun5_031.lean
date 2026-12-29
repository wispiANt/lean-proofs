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

-- Estimated work 42
theorem pay5_0186 : Group ([[7,5,4,2,1,0,11,10,9,8,3,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 68
theorem pay5_0187 : Group ([[7,5,3,2,1,0,11,10,9,8,4,6]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[7,5,3,2,1,0,11,10,9,8,4,6],
    [8,6,4,3,2,1,0,12,11,10,9,5,7],
    [8,6,4,3,2,1,12,0,11,10,9,5,7],
    [8,6,3,2,1,0,12,11,10,9,4,5,7],
    [8,5,3,2,1,0,12,11,10,9,4,7,6],
    [7,5,3,2,1,0,12,11,10,8,4,9,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay5_0188 : Word.endCheck 5 14 6 (terminal 5) [7,5,3,2,1,0,11,10,9,8,4,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 407
theorem pay5_0189 : ((Word.positions 6 [7,5,3,2,1,0,11,10,9,8,4,6]).take 10).all (Word.firstInsertion 5 14 6 (terminal 5) [7,5,3,2,1,0,11,10,9,8,4,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 113
theorem pay5_0190 : ((Word.positions 6 [7,5,3,2,1,0,11,10,9,8,4,6]).drop 10).all (Word.firstInsertion 5 14 6 (terminal 5) [7,5,3,2,1,0,11,10,9,8,4,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 234
theorem pay5_0191 : Group ([[8,6,4,3,2,1,0,12,11,10,9,5,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
