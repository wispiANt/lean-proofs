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
theorem pay9_0162 : Group ([[13,11,9,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,12,14,8,10],
    [13,10,9,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,11,14,8,12],
    [12,10,9,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,11,14,8,13],
    [12,10,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,11,13,9],
    [13,11,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,12,14,9,10],
    [13,10,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,11,14,9,12]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0163 : Group ([[12,10,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,11,14,9,13],
    [12,9,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,10,13,11],
    [11,9,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,10,13,12],
    [12,10,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,11,14,13,9],
    [12,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,10,14,13,11],
    [11,9,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,10,14,13,12]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 348
theorem pay9_0164 : Group ([[12,9,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,11,13,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 237
theorem pay9_0165 : Group ([[12,9,8,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,7,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 227
theorem pay9_0166 : Group ([[12,9,8,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,10,7,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 252
theorem pay9_0167 : Group ([[11,9,8,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,10,7,12]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
