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
theorem pay9_0714 : ((Word.positions 10 [11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,8,10]).take 19).all (Word.firstInsertion 9 11 10 (Word.listed [[12,10,8,7,6,5,4,3,21,2,1,0,20,19,18,17,16,15,14,13,9,11],
    [13,10,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,9,12,11]]) [11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,8,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 18
theorem pay9_0715 : ((Word.positions 10 [11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,8,10]).drop 19).all (Word.firstInsertion 9 11 10 (Word.listed [[12,10,8,7,6,5,4,3,21,2,1,0,20,19,18,17,16,15,14,13,9,11],
    [13,10,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,9,12,11]]) [11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,8,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 80
theorem pay9_0716 : Group ([[12,10,8,7,6,5,4,3,21,2,1,0,20,19,18,17,16,15,14,13,9,11],
    [13,10,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,9,12,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0717 : Word.endCheck 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,21,2,1,0,20,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,21,2,1,20,0,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,21,2,1,20,19,0,18,17,16,15,14,13,10,11]]) [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,9,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 413
theorem pay9_0718 : ((Word.positions 10 [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,9,10]).take 18).all (Word.firstInsertion 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,21,2,1,0,20,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,21,2,1,20,0,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,21,2,1,20,19,0,18,17,16,15,14,13,10,11]]) [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 30
theorem pay9_0719 : ((Word.positions 10 [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,9,10]).drop 18).all (Word.firstInsertion 9 11 10 (Word.listed [[12,9,8,7,6,5,4,3,21,2,1,0,20,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,22,2,1,0,21,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,21,2,1,20,0,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,21,2,1,20,19,0,18,17,16,15,14,13,10,11]]) [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
