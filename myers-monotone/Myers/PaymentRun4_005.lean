module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 417
theorem pay4_0030 : Group ([[7,4,2,1,0,10,9,8,6,3,5],
    [7,4,2,1,0,10,9,8,5,3,6],
    [6,4,2,1,0,10,9,8,5,3,7]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0031 : Word.endCheck 4 8 5 (Word.listed [[8,4,3,2,1,11,10,0,9,7,6,5],
    [8,4,3,2,1,11,10,0,9,7,5,6]]) [6,3,2,1,0,9,8,7,5,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 416
theorem pay4_0032 : ((Word.positions 5 [6,3,2,1,0,9,8,7,5,4]).take 4).all (Word.firstInsertion 4 8 5 (Word.listed [[8,4,3,2,1,11,10,0,9,7,6,5],
    [8,4,3,2,1,11,10,0,9,7,5,6]]) [6,3,2,1,0,9,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 399
theorem pay4_0033 : ((Word.positions 5 [6,3,2,1,0,9,8,7,5,4]).drop 4).all (Word.firstInsertion 4 8 5 (Word.listed [[8,4,3,2,1,11,10,0,9,7,6,5],
    [8,4,3,2,1,11,10,0,9,7,5,6]]) [6,3,2,1,0,9,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay4_0034 : Group ([[8,4,3,2,1,11,10,0,9,7,6,5],
    [8,4,3,2,1,11,10,0,9,7,5,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0035 : Word.endCheck 4 8 5 (terminal 4) [6,3,2,1,0,9,8,7,4,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

end Myers.Payment
