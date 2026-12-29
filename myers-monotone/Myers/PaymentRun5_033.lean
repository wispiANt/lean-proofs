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

-- Estimated work 294
theorem pay5_0198 : Group ([[8,5,4,2,1,12,0,11,10,9,6,3,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 335
theorem pay5_0199 : Group ([[7,5,4,2,1,12,0,11,10,9,6,3,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0200 : Word.endCheck 5 14 6 (Word.listed [[9,7,4,3,2,13,1,0,12,11,10,8,6,5],
    [9,7,4,3,2,13,1,0,12,11,10,8,5,6],
    [9,7,4,3,2,13,1,12,0,11,10,8,5,6]]) [7,5,3,2,1,11,0,10,9,8,6,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 402
theorem pay5_0201 : ((Word.positions 6 [7,5,3,2,1,11,0,10,9,8,6,4]).take 10).all (Word.firstInsertion 5 14 6 (Word.listed [[9,7,4,3,2,13,1,0,12,11,10,8,6,5],
    [9,7,4,3,2,13,1,0,12,11,10,8,5,6],
    [9,7,4,3,2,13,1,12,0,11,10,8,5,6]]) [7,5,3,2,1,11,0,10,9,8,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 30
theorem pay5_0202 : ((Word.positions 6 [7,5,3,2,1,11,0,10,9,8,6,4]).drop 10).all (Word.firstInsertion 5 14 6 (Word.listed [[9,7,4,3,2,13,1,0,12,11,10,8,6,5],
    [9,7,4,3,2,13,1,0,12,11,10,8,5,6],
    [9,7,4,3,2,13,1,12,0,11,10,8,5,6]]) [7,5,3,2,1,11,0,10,9,8,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 120
theorem pay5_0203 : Group ([[9,7,4,3,2,13,1,0,12,11,10,8,6,5],
    [9,7,4,3,2,13,1,0,12,11,10,8,5,6],
    [9,7,4,3,2,13,1,12,0,11,10,8,5,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
