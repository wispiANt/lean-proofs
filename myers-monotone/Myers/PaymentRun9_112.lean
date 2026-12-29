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

-- Estimated work 351
theorem pay9_0672 : Group ([[11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,12,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 384
theorem pay9_0673 : Group ([[11,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0674 : Word.endCheck 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 412
theorem pay9_0675 : ((Word.positions 10 [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11]).take 20).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 20
theorem pay9_0676 : ((Word.positions 10 [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11]).drop 20).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,9,12,11]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 340
theorem pay9_0677 : Group ([[10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
