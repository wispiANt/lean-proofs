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

-- Estimated work 372
theorem pay9_0252 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,9,12,11]).take 3).all (Word.firstInsertion 9 11 10 (Word.listed [[11,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,10,13,12],
    [12,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,9,13],
    [12,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,13,9],
    [12,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,13,10],
    [12,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,10,14,13,11],
    [11,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,10,14,13,12],
    [12,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,11,14,13,10]]) [10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,9,12,11]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 225
theorem pay9_0253 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,9,12,11]).drop 3).all (Word.firstInsertion 9 11 10 (Word.listed [[11,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,10,13,12],
    [12,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,9,13],
    [12,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,13,9],
    [12,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,13,10],
    [12,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,10,14,13,11],
    [11,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,10,14,13,12],
    [12,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,11,14,13,10]]) [10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,9,12,11]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 280
theorem pay9_0254 : Group ([[11,9,8,7,6,5,4,3,2,21,1,0,20,19,18,17,16,15,14,10,13,12],
    [12,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,9,13],
    [12,10,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,13,9],
    [12,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,11,14,13,10],
    [12,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,10,14,13,11],
    [11,9,8,7,6,5,4,3,2,22,1,0,21,20,19,18,17,16,15,10,14,13,12],
    [12,9,8,7,6,5,4,3,2,22,1,21,0,20,19,18,17,16,15,11,14,13,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 185
theorem pay9_0255 : Group ([[11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,12,10,13,9]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 356
theorem pay9_0256 : Group ([[11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,12,9,13,10],
    [10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,12,9,13,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 71
theorem pay9_0257 : Group ([[11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,10]] : List (List ℕ)) (Word.level 9 9 (Word.maxSize 9 10) 11 (Word.listed [[11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,10],
    [12,9,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,8,11,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
