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

-- Estimated work 234
theorem pay9_0696 : Group ([[11,10,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,8,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 295
theorem pay9_0697 : Group ([[9,8,7,5,4,3,2,1,18,0,17,16,15,14,13,12,11,6,10]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0698 : Word.endCheck 9 11 9 (Word.listed [[11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,8,12,10],
    [10,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,8,12,11]]) [9,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 410
theorem pay9_0699 : ((Word.positions 9 [9,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,10]).take 17).all (Word.firstInsertion 9 11 9 (Word.listed [[11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,8,12,10],
    [10,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,8,12,11]]) [9,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 30
theorem pay9_0700 : ((Word.positions 9 [9,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,10]).drop 17).all (Word.firstInsertion 9 11 9 (Word.listed [[11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,8,12,10],
    [10,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,8,12,11]]) [9,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 226
theorem pay9_0701 : Group ([[11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,8,12,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
