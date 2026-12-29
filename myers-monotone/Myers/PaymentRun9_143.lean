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

-- Estimated work 205
theorem pay9_0858 : Group ([[9,7,5,4,3,2,16,1,0,15,14,13,12,11,10,6,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 247
theorem pay9_0859 : Group ([[9,6,5,4,3,2,16,1,0,15,14,13,12,11,10,7,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 284
theorem pay9_0860 : Group ([[8,6,5,4,3,2,16,1,0,15,14,13,12,11,10,7,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 391
theorem pay9_0861 : Group ([[6,5,4,3,2,1,14,0,13,12,11,10,9,8,7]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[7,6,5,4,3,2,15,1,0,14,13,12,11,10,9,8],
    [8,7,5,4,3,2,16,1,0,15,14,13,12,11,10,6,9],
    [8,6,5,4,3,2,16,1,0,15,14,13,12,11,10,9,7],
    [7,6,5,4,3,2,16,1,0,15,14,13,12,11,10,9,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0862 : Word.endCheck 9 11 8 (Word.listed []) [7,6,5,4,3,2,15,1,0,14,13,12,11,10,9,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 400
theorem pay9_0863 : ((Word.positions 8 [7,6,5,4,3,2,15,1,0,14,13,12,11,10,9,8]).take 10).all (Word.firstInsertion 9 11 8 (Word.listed []) [7,6,5,4,3,2,15,1,0,14,13,12,11,10,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
