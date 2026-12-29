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

-- Estimated work 334
theorem pay9_0726 : Group ([[10,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,11,12,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0727 : Word.endCheck 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 411
theorem pay9_0728 : ((Word.positions 10 [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,9]).take 10).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 213
theorem pay9_0729 : ((Word.positions 10 [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,9]).drop 10).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 406
theorem pay9_0730 : Group ([[11,9,8,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,7,10],
    [11,9,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,8,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 303
theorem pay9_0731 : Group ([[11,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,9,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
