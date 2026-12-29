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

-- Estimated work 211
theorem pay9_0846 : Group ([[8,6,4,3,2,1,14,0,13,12,11,10,9,5,7]] : List (List ℕ)) (run 9 11 7 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 294
theorem pay9_0847 : Group ([[8,5,4,3,2,1,14,0,13,12,11,10,9,6,7]] : List (List ℕ)) (run 9 11 7 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 331
theorem pay9_0848 : Group ([[7,5,4,3,2,1,14,0,13,12,11,10,9,6,8]] : List (List ℕ)) (run 9 11 7 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 75
theorem pay9_0849 : Group ([[6,5,4,3,2,1,13,0,12,11,10,9,8,7]] : List (List ℕ)) (Word.level 9 6 (Word.maxSize 9 7) 11 (Word.listed [[6,5,4,3,2,1,13,0,12,11,10,9,8,7],
    [7,6,4,3,2,1,14,0,13,12,11,10,9,5,8],
    [7,5,4,3,2,1,14,0,13,12,11,10,9,8,6],
    [6,5,4,3,2,1,14,0,13,12,11,10,9,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0850 : Word.endCheck 9 11 7 (Word.listed []) [6,5,4,3,2,1,13,0,12,11,10,9,8,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 402
theorem pay9_0851 : ((Word.positions 7 [6,5,4,3,2,1,13,0,12,11,10,9,8,7]).take 5).all (Word.firstInsertion 9 11 7 (Word.listed []) [6,5,4,3,2,1,13,0,12,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
