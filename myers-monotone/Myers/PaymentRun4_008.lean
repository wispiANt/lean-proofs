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

-- Estimated work 281
theorem pay4_0048 : ((Word.positions 5 [6,3,2,1,9,0,8,7,5,4]).take 2).all (Word.firstInsertion 4 8 5 (Word.listed [[8,4,3,2,11,1,0,10,9,7,6,5],
    [8,4,3,2,11,1,0,10,9,7,5,6]]) [6,3,2,1,9,0,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 392
theorem pay4_0049 : (((Word.positions 5 [6,3,2,1,9,0,8,7,5,4]).drop 2).take 7).all (Word.firstInsertion 4 8 5 (Word.listed [[8,4,3,2,11,1,0,10,9,7,6,5],
    [8,4,3,2,11,1,0,10,9,7,5,6]]) [6,3,2,1,9,0,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 300
theorem pay4_0050 : (((Word.positions 5 [6,3,2,1,9,0,8,7,5,4]).drop 2).drop 7).all (Word.firstInsertion 4 8 5 (Word.listed [[8,4,3,2,11,1,0,10,9,7,6,5],
    [8,4,3,2,11,1,0,10,9,7,5,6]]) [6,3,2,1,9,0,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay4_0051 : Group ([[8,4,3,2,11,1,0,10,9,7,6,5],
    [8,4,3,2,11,1,0,10,9,7,5,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0052 : Word.endCheck 4 8 5 (terminal 4) [6,3,2,1,9,0,8,7,4,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 325
theorem pay4_0053 : ((Word.positions 5 [6,3,2,1,9,0,8,7,4,5]).take 2).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,9,0,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

end Myers.Payment
