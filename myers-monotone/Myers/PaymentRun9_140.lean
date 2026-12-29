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

-- Estimated work 260
theorem pay9_0840 : Group ([[7,6,5,4,3,2,1,16,15,0,14,13,12,11,10,9,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 129
theorem pay9_0841 : Group ([[6,5,4,3,2,1,12,0,11,10,9,8,7]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 75
theorem pay9_0842 : Group ([[7,5,4,3,2,1,13,0,12,11,10,9,8,6]] : List (List ℕ)) (Word.level 9 6 (Word.maxSize 9 7) 11 (Word.listed [[7,5,4,3,2,1,13,0,12,11,10,9,8,6],
    [8,6,4,3,2,1,14,0,13,12,11,10,9,5,7],
    [8,5,4,3,2,1,14,0,13,12,11,10,9,6,7],
    [7,5,4,3,2,1,14,0,13,12,11,10,9,6,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0843 : Word.endCheck 9 11 7 (Word.listed []) [7,5,4,3,2,1,13,0,12,11,10,9,8,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 411
theorem pay9_0844 : ((Word.positions 7 [7,5,4,3,2,1,13,0,12,11,10,9,8,6]).take 7).all (Word.firstInsertion 9 11 7 (Word.listed []) [7,5,4,3,2,1,13,0,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 157
theorem pay9_0845 : ((Word.positions 7 [7,5,4,3,2,1,13,0,12,11,10,9,8,6]).drop 7).all (Word.firstInsertion 9 11 7 (Word.listed []) [7,5,4,3,2,1,13,0,12,11,10,9,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
