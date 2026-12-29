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

-- Estimated work 359
theorem pay9_0660 : (((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10]).drop 2).drop 10).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 230
theorem pay9_0661 : Group ([[12,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0662 : Word.endCheck 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 389
theorem pay9_0663 : ((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10]).take 11).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 315
theorem pay9_0664 : ((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10]).drop 11).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0665 : Word.endCheck 9 11 9 (Word.listed [[10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11],
    [11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,12],
    [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11],
    [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,11],
    [11,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,9,12,11]]) [9,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

end Myers.Payment
