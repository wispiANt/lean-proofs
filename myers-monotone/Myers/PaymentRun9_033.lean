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

-- Estimated work 420
theorem pay9_0198 : ((Word.positions 10 [11,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,10]).take 17).all (Word.firstInsertion 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,10,13,11],
    [13,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,9,12],
    [13,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,12,10]]) [11,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 52
theorem pay9_0199 : ((Word.positions 10 [11,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,10]).drop 17).all (Word.firstInsertion 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,10,13,11],
    [13,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,9,12],
    [13,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,12,10]]) [11,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 120
theorem pay9_0200 : Group ([[12,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,10,13,11],
    [13,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,9,12],
    [13,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,12,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0201 : Word.endCheck 9 11 10 (Word.listed [[11,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,10,13,12],
    [12,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,9,13],
    [12,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,13,9],
    [12,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,13,10],
    [12,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,10,14,13,11],
    [11,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,10,14,13,12]]) [10,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,11] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 414
theorem pay9_0202 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,11]).take 10).all (Word.firstInsertion 9 11 10 (Word.listed [[11,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,10,13,12],
    [12,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,9,13],
    [12,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,13,9],
    [12,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,13,10],
    [12,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,10,14,13,11],
    [11,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,10,14,13,12]]) [10,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,11]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 123
theorem pay9_0203 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,11]).drop 10).all (Word.firstInsertion 9 11 10 (Word.listed [[11,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,10,13,12],
    [12,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,9,13],
    [12,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,13,9],
    [12,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,11,14,13,10],
    [12,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,10,14,13,11],
    [11,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,10,14,13,12]]) [10,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,9,12,11]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
