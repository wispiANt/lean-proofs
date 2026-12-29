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
theorem pay9_0168 : Word.endCheck 9 11 10 (terminal 9) [11,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,10,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 414
theorem pay9_0169 : ((Word.positions 10 [11,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,10,8]).take 15).all (Word.firstInsertion 9 11 10 (terminal 9) [11,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,10,8]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 39
theorem pay9_0170 : ((Word.positions 10 [11,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,10,8]).drop 15).all (Word.firstInsertion 9 11 10 (terminal 9) [11,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,10,8]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 387
theorem pay9_0171 : Group ([[12,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,8,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 290
theorem pay9_0172 : Group ([[12,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,10,8,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 409
theorem pay9_0173 : Group ([[11,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,10,8,12]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
