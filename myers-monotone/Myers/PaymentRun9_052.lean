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

-- Estimated work 94
theorem pay9_0312 : ((Word.positions 10 [9,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,10,11]).drop 12).all (Word.firstInsertion 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,10,11]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 391
theorem pay9_0313 : Group ([[10,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,12,8]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 148
theorem pay9_0314 : Group ([[10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,8,11]] : List (List ℕ)) (Word.level 9 9 (Word.maxSize 9 10) 11 (Word.listed [[10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,8,11],
    [11,10,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,8,12,9],
    [11,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,8,12,10],
    [10,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,8,12,11]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 408
theorem pay9_0315 : Group ([[10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,8,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 263
theorem pay9_0316 : Group ([[11,10,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,8,12,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 313
theorem pay9_0317 : Group ([[11,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,8,12,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
