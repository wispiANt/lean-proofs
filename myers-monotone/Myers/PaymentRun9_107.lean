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

-- Estimated work 375
theorem pay9_0642 : Group ([[11,9,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,8]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 281
theorem pay9_0643 : Group ([[12,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,11,8,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0644 : Word.endCheck 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 265
theorem pay9_0645 : ((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]).take 1).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 263
theorem pay9_0646 : (((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]).drop 1).take 1).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 383
theorem pay9_0647 : ((((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]).drop 1).drop 1).take 9).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
