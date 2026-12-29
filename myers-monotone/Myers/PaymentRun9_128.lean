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

-- Estimated work 56
theorem pay9_0768 : (((Word.positions 10 [9,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,10]).drop 2).drop 14).all (Word.firstInsertion 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 175
theorem pay9_0769 : Group ([[10,9,8,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,7,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 264
theorem pay9_0770 : Group ([[10,9,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,8,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0771 : Word.endCheck 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,11,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 420
theorem pay9_0772 : ((Word.positions 10 [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,11,9]).take 23).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,11,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 3
theorem pay9_0773 : ((Word.positions 10 [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,11,9]).drop 23).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,11,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
