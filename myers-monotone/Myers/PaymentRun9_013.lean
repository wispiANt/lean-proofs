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

-- Estimated work 413
theorem pay9_0078 : Group ([[11,8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,10,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 235
theorem pay9_0079 : Group ([[11,8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,10,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0080 : Word.endCheck 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 375
theorem pay9_0081 : ((Word.positions 9 [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8]).take 2).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 395
theorem pay9_0082 : (((Word.positions 9 [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8]).drop 2).take 12).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 192
theorem pay9_0083 : (((Word.positions 9 [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8]).drop 2).drop 12).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
