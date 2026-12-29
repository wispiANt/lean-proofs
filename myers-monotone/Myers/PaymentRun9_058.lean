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

-- Estimated work 320
theorem pay9_0348 : Group ([[12,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,13,11,14,10],
    [12,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,13,10,14,11],
    [11,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,13,10,14,12],
    [11,9,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,13,12,10,14],
    [12,10,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,14,13,11,15,9],
    [12,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,14,13,11,15,10],
    [12,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,14,13,10,15,11],
    [11,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,14,13,10,15,12]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 296
theorem pay9_0349 : Group ([[12,10,9,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,8,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 394
theorem pay9_0350 : Group ([[12,10,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,9,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 258
theorem pay9_0351 : Group ([[11,9,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,12,13,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 233
theorem pay9_0352 : Group ([[11,9,8,7,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,6,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 404
theorem pay9_0353 : Group ([[11,9,8,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,7,10]] : List (List ℕ)) (Word.level 9 10 (Word.maxSize 9 11) 11 (Word.listed [[12,10,9,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,13,8,11],
    [13,11,9,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,8,12,10],
    [13,10,9,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,8,12,11],
    [13,10,9,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,8,11,12],
    [12,10,9,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,14,8,11,13],
    [13,10,9,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,14,8,12,11]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
