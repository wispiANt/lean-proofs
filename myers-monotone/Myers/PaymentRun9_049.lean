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

-- Estimated work 412
theorem pay9_0294 : Group ([[11,10,8,7,6,5,4,3,2,1,0,21,20,19,18,17,16,15,14,12,13,9],
    [11,10,9,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,12,8],
    [12,11,9,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,8,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 137
theorem pay9_0295 : Group ([[11,10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,12,9]] : List (List ℕ)) (Word.level 9 10 (Word.maxSize 9 11) 11 (Word.listed [[13,12,9,8,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,14,10,7,11],
    [12,11,9,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,10,8],
    [13,12,9,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,14,10,8,11],
    [12,11,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,10,9],
    [13,12,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,14,10,9,11],
    [12,11,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,9,10],
    [11,10,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,13,9,14,10],
    [12,11,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,14,13,9,15,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 360
theorem pay9_0296 : Group ([[13,12,9,8,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,14,10,7,11],
    [12,11,9,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,10,8],
    [13,12,9,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,14,10,8,11],
    [12,11,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,10,9],
    [13,12,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,14,10,9,11],
    [12,11,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,13,9,10],
    [11,10,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,12,9,13],
    [12,11,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,15,13,9,14,10],
    [12,11,8,7,6,5,4,3,2,1,22,0,21,20,19,18,17,16,14,13,9,15,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 307
theorem pay9_0297 : Group ([[10,9,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,11,12],
    [11,10,8,7,6,5,4,3,2,1,21,0,20,19,18,17,16,15,14,12,13,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 300
theorem pay9_0298 : Group ([[10,9,8,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,7]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 362
theorem pay9_0299 : Group ([[11,10,8,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,7,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
