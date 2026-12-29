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

-- Estimated work 416
theorem pay9_0684 : (((Word.positions 9 [8,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,9]).drop 2).take 11).all (Word.firstInsertion 9 11 9 (Word.listed [[11,10,8,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,7,9],
    [10,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,8,9],
    [9,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,11],
    [10,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,11,12,8],
    [10,9,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,8,9]]) [8,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 92
theorem pay9_0685 : (((Word.positions 9 [8,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,9]).drop 2).drop 11).all (Word.firstInsertion 9 11 9 (Word.listed [[11,10,8,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,7,9],
    [10,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,8,9],
    [9,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,11],
    [10,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,11,12,8],
    [10,9,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,8,9]]) [8,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 256
theorem pay9_0686 : Group ([[11,10,8,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,12,7,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0687 : Word.endCheck 9 11 10 (terminal 9) [10,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,11,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 418
theorem pay9_0688 : ((Word.positions 10 [10,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,11,8]).take 15).all (Word.firstInsertion 9 11 10 (terminal 9) [10,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,11,8]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 38
theorem pay9_0689 : ((Word.positions 10 [10,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,11,8]).drop 15).all (Word.firstInsertion 9 11 10 (terminal 9) [10,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,11,8]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
