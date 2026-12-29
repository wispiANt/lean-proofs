module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.WordWalk
public import Myers.WordFront
public import Myers.WordScan
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 261
theorem pay9_0234 : ((((Word.positions 10 [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,10]).drop 1).drop 1).take 1).all (Word.firstInsertion 9 11 10 (Word.listed [[13,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,12,10]]) [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 370
theorem pay9_0235 : (((((Word.positions 10 [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,10]).drop 1).drop 1).drop 1).take 9).all (Word.firstInsertion 9 11 10 (Word.listed [[13,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,12,10]]) [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 359
theorem pay9_0236 : (((((Word.positions 10 [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,10]).drop 1).drop 1).drop 1).drop 9).all (Word.firstInsertion 9 11 10 (Word.listed [[13,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,12,10]]) [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 40
theorem pay9_0237 : Group ([[13,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,12,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0238 : Word.endCheck 9 11 10 (Word.listed [[12,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,9],
    [13,11,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,10]]) [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 314
theorem pay9_0239 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11]).take 2).all (Word.firstInsertion 9 11 10 (Word.listed [[12,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,9],
    [13,11,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,10]]) [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
