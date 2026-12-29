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

-- Estimated work 238
theorem pay9_0606 : (((Word.positions 10 [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,10]).drop 1).take 1).all (Word.firstInsertion 9 11 10 (Word.listed [[11,10,9,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,8],
    [12,11,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,8,10],
    [11,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,13],
    [11,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,9,10],
    [10,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,12],
    [11,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,13,9],
    [11,10,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,13,9,10]]) [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 407
theorem pay9_0607 : ((((Word.positions 10 [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,10]).drop 1).drop 1).take 11).all (Word.firstInsertion 9 11 10 (Word.listed [[11,10,9,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,8],
    [12,11,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,8,10],
    [11,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,13],
    [11,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,9,10],
    [10,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,12],
    [11,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,13,9],
    [11,10,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,13,9,10]]) [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 166
theorem pay9_0608 : ((((Word.positions 10 [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,10]).drop 1).drop 1).drop 11).all (Word.firstInsertion 9 11 10 (Word.listed [[11,10,9,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,8],
    [12,11,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,8,10],
    [11,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,13],
    [11,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,9,10],
    [10,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,12],
    [11,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,13,9],
    [11,10,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,13,9,10]]) [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 360
theorem pay9_0609 : Group ([[11,10,9,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,8],
    [12,11,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,8,10],
    [11,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,13],
    [11,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,13,9,10],
    [10,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,12],
    [11,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,13,9],
    [11,10,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,12,9],
    [12,11,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,13,9,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 245
theorem pay9_0610 : Group ([[10,9,8,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,7,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 378
theorem pay9_0611 : Group ([[10,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,8,11]] : List (List ℕ)) (Word.level 9 10 (Word.maxSize 9 11) 11 (Word.listed [[12,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,9,13,11],
    [11,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,9,13,12]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
