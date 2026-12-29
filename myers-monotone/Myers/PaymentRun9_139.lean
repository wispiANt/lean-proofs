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

-- Estimated work 165
theorem pay9_0834 : Group ([[9,7,5,4,3,2,1,16,15,0,14,13,12,11,10,6,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 413
theorem pay9_0835 : Group ([[9,6,5,4,3,2,1,16,15,0,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,16,15,0,14,13,12,11,10,7,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 329
theorem pay9_0836 : Group ([[6,5,4,3,2,1,0,14,13,12,11,10,9,8,7]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[7,6,5,4,3,2,1,15,14,0,13,12,11,10,9,8],
    [8,7,5,4,3,2,1,16,15,0,14,13,12,11,10,6,9],
    [8,6,5,4,3,2,1,16,15,0,14,13,12,11,10,9,7],
    [7,6,5,4,3,2,1,16,15,0,14,13,12,11,10,9,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 399
theorem pay9_0837 : Group ([[7,6,5,4,3,2,1,15,14,0,13,12,11,10,9,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 175
theorem pay9_0838 : Group ([[8,7,5,4,3,2,1,16,15,0,14,13,12,11,10,6,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 263
theorem pay9_0839 : Group ([[8,6,5,4,3,2,1,16,15,0,14,13,12,11,10,9,7]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
