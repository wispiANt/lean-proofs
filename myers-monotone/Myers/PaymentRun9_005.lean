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

-- Estimated work 61
theorem pay9_0030 : ((Word.positions 6 [5,4,3,2,1,0,11,10,9,8,7,6]).drop 10).all (Word.firstInsertion 9 11 6 (Word.listed []) [5,4,3,2,1,0,11,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 201
theorem pay9_0031 : Group ([[6,5,4,3,2,1,0,12,11,10,9,8,7]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 115
theorem pay9_0032 : Group ([[7,5,4,3,2,1,0,13,12,11,10,9,8,6]] : List (List ℕ)) (Word.level 9 6 (Word.maxSize 9 7) 11 (Word.listed [[7,5,4,3,2,1,0,13,12,11,10,9,8,6],
    [8,6,5,4,3,2,1,0,14,13,12,11,10,9,7],
    [8,6,5,4,3,2,1,14,0,13,12,11,10,9,7],
    [8,6,4,3,2,1,0,14,13,12,11,10,9,5,7],
    [8,5,4,3,2,1,0,14,13,12,11,10,9,6,7],
    [7,5,4,3,2,1,0,14,13,12,11,10,9,6,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0033 : Word.endCheck 9 11 7 (Word.listed []) [7,5,4,3,2,1,0,13,12,11,10,9,8,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 410
theorem pay9_0034 : ((Word.positions 7 [7,5,4,3,2,1,0,13,12,11,10,9,8,6]).take 9).all (Word.firstInsertion 9 11 7 (Word.listed []) [7,5,4,3,2,1,0,13,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 77
theorem pay9_0035 : ((Word.positions 7 [7,5,4,3,2,1,0,13,12,11,10,9,8,6]).drop 9).all (Word.firstInsertion 9 11 7 (Word.listed []) [7,5,4,3,2,1,0,13,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
