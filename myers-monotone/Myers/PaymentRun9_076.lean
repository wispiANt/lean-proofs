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
theorem pay9_0456 : ((Word.positions 10 [9,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,12,10]).take 17).all (Word.firstInsertion 9 11 10 (Word.listed [[10,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,13,11],
    [11,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,9],
    [11,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,10],
    [10,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,11],
    [10,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,11,12],
    [11,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,13,14,12,10],
    [10,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,13,14,12,11]]) [9,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,12,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 42
theorem pay9_0457 : ((Word.positions 10 [9,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,12,10]).drop 17).all (Word.firstInsertion 9 11 10 (Word.listed [[10,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,13,11],
    [11,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,9],
    [11,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,10],
    [10,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,11],
    [10,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,11,12],
    [11,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,13,14,12,10],
    [10,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,13,14,12,11]]) [9,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,11,12,10]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 280
theorem pay9_0458 : Group ([[10,9,8,7,6,5,4,3,2,1,21,20,0,19,18,17,16,15,14,12,13,11],
    [11,10,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,9],
    [11,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,10],
    [10,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,12,11],
    [10,9,8,7,6,5,4,3,2,1,22,21,0,20,19,18,17,16,15,13,14,11,12],
    [11,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,13,14,12,10],
    [10,9,8,7,6,5,4,3,2,1,22,21,20,0,19,18,17,16,15,13,14,12,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 175
theorem pay9_0459 : Group ([[9,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,12,11,13,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 188
theorem pay9_0460 : Group ([[9,8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,10]] : List (List ℕ)) (Word.level 9 9 (Word.maxSize 9 10) 11 (Word.listed [[10,9,8,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,7],
    [11,10,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,12,7,9],
    [10,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,11,7,12],
    [10,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,12,8,9],
    [9,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,10,11],
    [10,9,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,11,12,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 313
theorem pay9_0461 : Group ([[10,9,8,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,7]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
