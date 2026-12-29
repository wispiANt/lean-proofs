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

-- Estimated work 1
theorem pay9_0624 : Word.endCheck 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,1,19,18,17,0,16,15,14,13,12,11,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 392
theorem pay9_0625 : ((Word.positions 10 [9,8,7,6,5,4,3,2,1,19,18,17,0,16,15,14,13,12,11,10]).take 14).all (Word.firstInsertion 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,1,19,18,17,0,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 66
theorem pay9_0626 : ((Word.positions 10 [9,8,7,6,5,4,3,2,1,19,18,17,0,16,15,14,13,12,11,10]).drop 14).all (Word.firstInsertion 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,1,19,18,17,0,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 139
theorem pay9_0627 : Group ([[10,9,7,6,5,4,3,2,1,20,19,18,0,17,16,15,14,13,12,8,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 232
theorem pay9_0628 : Group ([[10,8,7,6,5,4,3,2,1,20,19,18,0,17,16,15,14,13,12,11,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 230
theorem pay9_0629 : Group ([[9,8,7,6,5,4,3,2,1,20,19,18,0,17,16,15,14,13,12,11,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
