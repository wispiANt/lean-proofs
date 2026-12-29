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

-- Estimated work 321
theorem pay9_0300 : Group ([[10,9,8,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,7,12]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0301 : Word.endCheck 9 11 10 (Word.listed [[12,11,9,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,12,9,13]]) [10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 414
theorem pay9_0302 : ((Word.positions 10 [10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,8]).take 12).all (Word.firstInsertion 9 11 10 (Word.listed [[12,11,9,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,12,9,13]]) [10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 94
theorem pay9_0303 : ((Word.positions 10 [10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,8]).drop 12).all (Word.firstInsertion 9 11 10 (Word.listed [[12,11,9,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,12,9,13]]) [10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 200
theorem pay9_0304 : Group ([[12,11,9,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,8],
    [12,11,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,13,10,9],
    [11,10,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,12,9,13]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0305 : Word.endCheck 9 11 10 (Word.listed [[12,11,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,9,10],
    [13,12,9,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,10,8,11],
    [13,12,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,10,9,11],
    [13,11,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,9,10,12],
    [12,11,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,9,10,13],
    [12,11,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,9,14,10],
    [12,11,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,14,13,9,15,10],
    [12,11,8,7,6,5,4,3,2,1,21,20,19,0,18,17,16,15,14,13,9,10],
    [13,12,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,14,10,9,11],
    [13,11,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,14,9,10,12],
    [12,11,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,14,9,10,13],
    [12,11,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,13,9,14,10]]) [11,10,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,8,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

end Myers.Payment
