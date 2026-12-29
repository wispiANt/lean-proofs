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

-- Estimated work 240
theorem pay9_0492 : Group ([[13,10,9,8,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,14,12,7,11],
    [12,10,9,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,13,11,8],
    [13,11,9,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,14,12,8,10],
    [13,10,9,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,14,12,8,11],
    [12,10,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,13,11,9],
    [13,10,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,14,12,9,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0493 : Group ([[12,9,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,13,11,10],
    [11,9,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,14,12,10,13],
    [12,10,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,13,11,14,9],
    [12,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,13,11,14,10],
    [11,9,8,7,6,5,4,3,2,21,1,20,0,19,18,17,16,15,13,12,10,14],
    [12,10,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,14,13,11,15,9]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0494 : Group ([[12,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,14,13,11,15,10],
    [13,11,9,8,6,5,4,3,2,22,1,21,20,0,19,18,17,16,15,14,12,7,10],
    [13,10,9,8,6,5,4,3,2,22,1,21,20,0,19,18,17,16,15,14,12,7,11],
    [12,10,9,7,6,5,4,3,2,21,1,20,19,0,18,17,16,15,14,13,11,8],
    [13,11,9,7,6,5,4,3,2,22,1,21,20,0,19,18,17,16,15,14,12,8,10],
    [13,10,9,7,6,5,4,3,2,22,1,21,20,0,19,18,17,16,15,14,12,8,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0495 : Group ([[12,10,8,7,6,5,4,3,2,21,1,20,19,0,18,17,16,15,14,13,11,9],
    [13,10,8,7,6,5,4,3,2,22,1,21,20,0,19,18,17,16,15,14,12,9,11],
    [12,9,8,7,6,5,4,3,2,21,1,20,19,0,18,17,16,15,14,13,11,10],
    [11,9,8,7,6,5,4,3,2,21,1,20,19,0,18,17,16,15,14,12,10,13],
    [12,10,8,7,6,5,4,3,2,22,1,21,20,0,19,18,17,16,15,13,11,14,9],
    [12,9,8,7,6,5,4,3,2,22,1,21,20,0,19,18,17,16,15,13,11,14,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0496 : Group ([[12,9,8,7,6,5,4,3,2,22,1,21,20,0,19,18,17,16,14,13,11,15,10],
    [13,10,9,7,6,5,4,3,2,22,1,21,20,19,0,18,17,16,15,14,12,8,11],
    [12,10,8,7,6,5,4,3,2,21,1,20,19,18,0,17,16,15,14,13,11,9],
    [13,10,8,7,6,5,4,3,2,22,1,21,20,19,0,18,17,16,15,14,12,9,11],
    [12,9,8,7,6,5,4,3,2,21,1,20,19,18,0,17,16,15,14,13,11,10],
    [12,9,8,7,6,5,4,3,2,22,1,21,20,19,0,18,17,16,15,13,11,14,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 261
theorem pay9_0497 : Group ([[11,9,8,7,5,4,3,2,1,20,0,19,18,17,16,15,14,13,12,6,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
