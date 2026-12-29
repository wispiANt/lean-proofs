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

-- Estimated work 410
theorem pay9_0666 : ((Word.positions 9 [9,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,10]).take 12).all (Word.firstInsertion 9 11 9 (Word.listed [[10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11],
    [11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,12],
    [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11],
    [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,11],
    [11,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,9,12,11]]) [9,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 70
theorem pay9_0667 : ((Word.positions 9 [9,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,10]).drop 12).all (Word.firstInsertion 9 11 9 (Word.listed [[10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11],
    [11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,12],
    [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11],
    [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,11],
    [11,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,9,12,11]]) [9,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0668 : Word.endCheck 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 412
theorem pay9_0669 : ((Word.positions 10 [10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11]).take 11).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 187
theorem pay9_0670 : ((Word.positions 10 [10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11]).drop 11).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,11]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 298
theorem pay9_0671 : Group ([[11,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,12]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
