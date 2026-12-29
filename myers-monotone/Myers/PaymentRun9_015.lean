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

-- Estimated work 232
theorem pay9_0090 : Group ([[10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 265
theorem pay9_0091 : Group ([[9,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,10]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 116
theorem pay9_0092 : Group ([[10,8,6,5,4,3,2,1,0,17,16,15,14,13,12,11,7,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 337
theorem pay9_0093 : Group ([[9,7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,8]] : List (List ℕ)) (Word.level 9 8 (Word.maxSize 9 9) 11 (Word.listed [[10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8],
    [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,10],
    [10,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,9,11,8],
    [10,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,8,11,9],
    [9,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,8,11,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0094 : Word.endCheck 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 401
theorem pay9_0095 : ((Word.positions 9 [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8]).take 2).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
