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

-- Estimated work 320
theorem pay9_0180 : Group ([[13,10,9,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,11,8],
    [14,10,9,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,12,8,11],
    [14,10,9,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,11,8,12],
    [13,10,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,11,9],
    [13,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,11,10],
    [13,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,10,11],
    [13,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,11,10,12],
    [12,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,11,10,13]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 360
theorem pay9_0181 : Group ([[13,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,12,11,14,10],
    [13,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,12,10,14,11],
    [13,10,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,12,11,9],
    [13,9,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,12,11,10],
    [13,9,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,12,10,11],
    [13,9,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,11,10,12],
    [12,9,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,11,10,13],
    [13,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,12,11,14,10],
    [13,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,12,10,14,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0182 : Word.endCheck 9 11 10 (Word.listed [[13,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,11,12,10]]) [11,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,9,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 265
theorem pay9_0183 : ((Word.positions 10 [11,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,9,10]).take 1).all (Word.firstInsertion 9 11 10 (Word.listed [[13,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,11,12,10]]) [11,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 263
theorem pay9_0184 : (((Word.positions 10 [11,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,9,10]).drop 1).take 1).all (Word.firstInsertion 9 11 10 (Word.listed [[13,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,11,12,10]]) [11,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 345
theorem pay9_0185 : ((((Word.positions 10 [11,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,9,10]).drop 1).drop 1).take 8).all (Word.firstInsertion 9 11 10 (Word.listed [[13,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,11,12,10]]) [11,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
