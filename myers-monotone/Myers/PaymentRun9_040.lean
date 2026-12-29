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

-- Estimated work 418
theorem pay9_0240 : (((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11]).drop 2).take 13).all (Word.firstInsertion 9 11 10 (Word.listed [[12,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,9],
    [13,11,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,10]]) [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 79
theorem pay9_0241 : (((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11]).drop 2).drop 13).all (Word.firstInsertion 9 11 10 (Word.listed [[12,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,9],
    [13,11,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,10]]) [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 80
theorem pay9_0242 : Group ([[12,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,9],
    [13,11,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0243 : Word.endCheck 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,10],
    [13,10,9,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,8,11],
    [13,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,11],
    [13,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,10,11],
    [12,9,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,11,13,10],
    [13,10,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,12,14,9,11],
    [13,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,12,14,10,11]]) [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,12,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 416
theorem pay9_0244 : ((Word.positions 10 [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,12,9]).take 13).all (Word.firstInsertion 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,10],
    [13,10,9,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,8,11],
    [13,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,11],
    [13,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,10,11],
    [12,9,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,11,13,10],
    [13,10,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,12,14,9,11],
    [13,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,12,14,10,11]]) [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,12,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 70
theorem pay9_0245 : ((Word.positions 10 [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,12,9]).drop 13).all (Word.firstInsertion 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,11,13,10],
    [13,10,9,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,8,11],
    [13,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,9,11],
    [13,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,12,14,10,11],
    [12,9,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,11,13,10],
    [13,10,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,12,14,9,11],
    [13,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,12,14,10,11]]) [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,12,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
