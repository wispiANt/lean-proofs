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
theorem pay9_0258 : Word.endCheck 9 11 10 (terminal 9) [11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 377
theorem pay9_0259 : ((Word.positions 10 [11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,10]).take 10).all (Word.firstInsertion 9 11 10 (terminal 9) [11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 377
theorem pay9_0260 : ((Word.positions 10 [11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,10]).drop 10).all (Word.firstInsertion 9 11 10 (terminal 9) [11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 311
theorem pay9_0261 : Group ([[12,9,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,8,11,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 239
theorem pay9_0262 : Group ([[10,8,7,5,4,3,2,1,0,18,17,16,15,14,13,12,11,6,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 333
theorem pay9_0263 : Group ([[10,8,6,5,4,3,2,1,0,18,17,16,15,14,13,12,11,7,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
