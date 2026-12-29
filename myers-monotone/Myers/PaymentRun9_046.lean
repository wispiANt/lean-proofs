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

-- Estimated work 298
theorem pay9_0276 : Group ([[11,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,9,12,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 331
theorem pay9_0277 : Group ([[10,8,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,9,12,11]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 272
theorem pay9_0278 : Group ([[9,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,10,11,8]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 112
theorem pay9_0279 : Group ([[8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9]] : List (List ℕ)) (Word.level 9 8 (Word.maxSize 9 9) 11 (Word.listed [[8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9],
    [9,8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,11,10],
    [10,9,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,8,11],
    [10,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,9],
    [9,8,7,6,5,4,3,2,1,0,19,18,17,16,15,14,13,12,11,10],
    [9,8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,10],
    [10,9,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,8,11],
    [10,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,9],
    [9,8,7,6,5,4,3,2,1,19,0,18,17,16,15,14,13,12,11,10],
    [9,8,7,5,4,3,2,1,0,18,17,16,15,14,13,12,11,6,10],
    [9,8,6,5,4,3,2,1,0,18,17,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,11,10,9],
    [8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,10,11,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0280 : Word.endCheck 9 11 9 (Word.listed [[11,10,8,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,7,9],
    [10,9,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,8,9],
    [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,10,11],
    [10,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,11,12,8]]) [8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 325
theorem pay9_0281 : ((Word.positions 9 [8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9]).take 2).all (Word.firstInsertion 9 11 9 (Word.listed [[11,10,8,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,7,9],
    [10,9,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,8],
    [11,10,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,8,9],
    [9,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,10,11],
    [10,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,11,12,8]]) [8,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,10,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
