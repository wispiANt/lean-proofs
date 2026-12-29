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

-- Estimated work 395
theorem pay9_0270 : Group ([[9,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,11,8,10]] : List (List ℕ)) (Word.level 9 9 (Word.maxSize 9 10) 11 (Word.listed [[10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,9,11],
    [11,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,10,8,12],
    [11,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,9,12,11]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0271 : Word.endCheck 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,9,11] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 407
theorem pay9_0272 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,9,11]).take 14).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,9,11]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 79
theorem pay9_0273 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,9,11]).drop 14).all (Word.firstInsertion 9 11 10 (terminal 9) [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,9,11]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 235
theorem pay9_0274 : Group ([[11,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,10,8,12]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 271
theorem pay9_0275 : Group ([[11,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,10,12,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
