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

-- Estimated work 280
theorem pay9_0630 : Group ([[8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,10,11,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 129
theorem pay9_0631 : Group ([[8,7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9]] : List (List ℕ)) (Word.level 9 8 (Word.maxSize 9 9) 11 (Word.listed [[9,8,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,7],
    [10,9,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 399
theorem pay9_0632 : Group ([[9,8,6,5,4,3,2,1,17,0,16,15,14,13,12,11,10,7]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 403
theorem pay9_0633 : Group ([[10,9,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,7,8]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 95
theorem pay9_0634 : Group ([[9,8,6,5,4,3,2,1,17,0,16,15,14,13,12,11,7,10]] : List (List ℕ)) (Word.level 9 8 (Word.maxSize 9 9) 11 (Word.listed [[10,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,7,11,9],
    [9,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,7,11,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 232
theorem pay9_0635 : Group ([[10,8,6,5,4,3,2,1,18,0,17,16,15,14,13,12,7,11,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
