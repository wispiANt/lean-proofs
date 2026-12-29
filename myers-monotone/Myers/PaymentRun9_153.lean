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

-- Estimated work 216
theorem pay9_0918 : Group ([[4,6,1,7,0,8,2,5,3],
    [3,6,1,7,0,8,2,5,4]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 338
theorem pay9_0919 : Group ([[3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 47
theorem pay9_0920 : Group ([[2,4,5,0,1,3]] : List (List ℕ)) (Word.level 9 2 (Word.maxSize 9 3) 11 (Word.listed [[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3],
    [2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 315
theorem pay9_0921 : Group ([[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 266
theorem pay9_0922 : Group ([[2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
