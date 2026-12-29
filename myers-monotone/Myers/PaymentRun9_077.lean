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

-- Estimated work 391
theorem pay9_0462 : Group ([[11,10,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,12,7,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 362
theorem pay9_0463 : Group ([[10,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,11,7,12]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0464 : Word.endCheck 9 11 10 (Word.listed [[12,11,9,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,12,9,13]]) [10,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 390
theorem pay9_0465 : ((Word.positions 10 [10,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,8]).take 10).all (Word.firstInsertion 9 11 10 (Word.listed [[12,11,9,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,12,9,13]]) [10,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 150
theorem pay9_0466 : ((Word.positions 10 [10,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,8]).drop 10).all (Word.firstInsertion 9 11 10 (Word.listed [[12,11,9,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,12,9,13]]) [10,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 200
theorem pay9_0467 : Group ([[12,11,9,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,12,9,13]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

end Myers.Payment
