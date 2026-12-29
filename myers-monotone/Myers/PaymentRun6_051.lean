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

-- Estimated work 1
theorem pay6_0306 : Word.endCheck 6 8 7 (Word.listed [[8,7,5,4,3,15,2,1,0,14,13,12,11,10,9,6],
    [9,8,5,4,3,16,2,1,0,15,14,13,12,11,10,6,7]]) [6,5,4,3,2,13,1,0,12,11,10,9,8,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 410
theorem pay6_0307 : ((Word.positions 7 [6,5,4,3,2,13,1,0,12,11,10,9,8,7]).take 7).all (Word.firstInsertion 6 8 7 (Word.listed [[8,7,5,4,3,15,2,1,0,14,13,12,11,10,9,6],
    [9,8,5,4,3,16,2,1,0,15,14,13,12,11,10,6,7]]) [6,5,4,3,2,13,1,0,12,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 156
theorem pay6_0308 : ((Word.positions 7 [6,5,4,3,2,13,1,0,12,11,10,9,8,7]).drop 7).all (Word.firstInsertion 6 8 7 (Word.listed [[8,7,5,4,3,15,2,1,0,14,13,12,11,10,9,6],
    [9,8,5,4,3,16,2,1,0,15,14,13,12,11,10,6,7]]) [6,5,4,3,2,13,1,0,12,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay6_0309 : Group ([[8,7,5,4,3,15,2,1,0,14,13,12,11,10,9,6],
    [9,8,5,4,3,16,2,1,0,15,14,13,12,11,10,6,7]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 140
theorem pay6_0310 : Group ([[7,6,5,3,2,14,1,0,13,12,11,10,9,4,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 222
theorem pay6_0311 : Group ([[7,6,4,3,2,14,1,0,13,12,11,10,9,5,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
