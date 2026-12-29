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

-- Estimated work 358
theorem pay9_0594 : Group ([[11,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,9,10]] : List (List ℕ)) (Word.level 9 10 (Word.maxSize 9 11) 11 (Word.listed [[12,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,10,11]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 200
theorem pay9_0595 : Group ([[12,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,10,11],
    [13,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,8,12],
    [13,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,9,12],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,10,14,11],
    [12,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,10,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 395
theorem pay9_0596 : Group ([[10,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,9,11]] : List (List ℕ)) (Word.level 9 10 (Word.maxSize 9 11) 11 (Word.listed [[11,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,10,12],
    [12,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,8,13],
    [12,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,9,13],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,13,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,10,13,11],
    [11,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,10,13,12],
    [11,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,10,14,12],
    [11,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,10,12],
    [12,9,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,11,13,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,10,13,11],
    [11,9,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,10,13,12]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 200
theorem pay9_0597 : Group ([[11,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,10,12],
    [12,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,8,13],
    [12,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,9,13],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,11,13,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,10,13,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0598 : Group ([[11,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,10,13,12],
    [11,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,10,14,12],
    [11,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,10,12],
    [12,9,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,11,13,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,10,13,11],
    [11,9,8,7,6,5,4,3,2,22,21,1,20,0,19,18,17,16,15,14,10,13,12]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 254
theorem pay9_0599 : Group ([[10,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,11,12,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
