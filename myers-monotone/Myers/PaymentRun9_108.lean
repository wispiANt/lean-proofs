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

-- Estimated work 414
theorem pay9_0648 : ((((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]).drop 1).drop 1).drop 9).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,10,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0649 : Word.endCheck 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,10,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 394
theorem pay9_0650 : ((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,10,9]).take 10).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,10,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 392
theorem pay9_0651 : ((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,10,9]).drop 10).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,10,9]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 298
theorem pay9_0652 : Group ([[10,8,7,5,4,3,2,1,18,0,17,16,15,14,13,12,11,6,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 401
theorem pay9_0653 : Group ([[10,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
