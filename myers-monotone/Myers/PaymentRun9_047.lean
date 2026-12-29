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

-- Estimated work 380
theorem pay9_0282 : ((Word.positions 9 [8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9]).drop 2).all (Word.firstInsertion 9 11 9 (Word.listed [[11,10,8,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,7,9],
    [10,9,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,8,9],
    [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,10,11],
    [10,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,11,12,8]]) [8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 196
theorem pay9_0283 : Group ([[11,10,8,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,7,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 363
theorem pay9_0284 : Group ([[10,9,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,8]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 356
theorem pay9_0285 : Group ([[11,10,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,8,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 303
theorem pay9_0286 : Group ([[9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,10,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 227
theorem pay9_0287 : Group ([[10,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,11,12,8]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
