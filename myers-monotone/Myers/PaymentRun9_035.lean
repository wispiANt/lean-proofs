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

-- Estimated work 317
theorem pay9_0210 : ((Word.positions 10 [11,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,8,10]).drop 11).all (Word.firstInsertion 9 11 10 (terminal 9) [11,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,8,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 289
theorem pay9_0211 : Group ([[12,9,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,8,11,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 350
theorem pay9_0212 : Group ([[10,8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,9]] : List (List ℕ)) (Word.level 9 9 (Word.maxSize 9 10) 11 (Word.listed [[12,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,11,7,10],
    [12,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,7,11],
    [11,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,7,12],
    [11,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,10,8],
    [12,9,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,11,8,10],
    [12,9,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,8,11],
    [11,9,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,8,12],
    [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,10,9],
    [11,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,10],
    [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,9,11],
    [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,12,9],
    [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,9,12,10],
    [10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,9,12,11],
    [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,12,10,13,9],
    [11,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,12,9,13,10],
    [10,8,7,6,5,4,3,2,1,20,0,19,18,17,16,15,14,12,9,13,11]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 237
theorem pay9_0213 : Group ([[12,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,11,7,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 239
theorem pay9_0214 : Group ([[12,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,7,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 258
theorem pay9_0215 : Group ([[11,9,8,6,5,4,3,2,1,20,0,19,18,17,16,15,14,13,10,7,12]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
