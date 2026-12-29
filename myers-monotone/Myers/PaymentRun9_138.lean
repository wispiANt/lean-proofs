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

-- Estimated work 403
theorem pay9_0828 : Group ([[9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,8]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 399
theorem pay9_0829 : Group ([[8,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0830 : Group ([[7,6,5,4,3,2,1,16,0,15,14,13,12,11,9,10,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 194
theorem pay9_0831 : Group ([[7,6,4,3,2,1,0,14,13,12,11,10,9,5,8]] : List (List ℕ)) (run 9 11 7 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 333
theorem pay9_0832 : Group ([[7,5,4,3,2,1,0,14,13,12,11,10,9,8,6]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[8,6,5,4,3,2,1,15,14,0,13,12,11,10,9,7],
    [9,7,5,4,3,2,1,16,15,0,14,13,12,11,10,6,8],
    [9,6,5,4,3,2,1,16,15,0,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,16,15,0,14,13,12,11,10,7,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 397
theorem pay9_0833 : Group ([[8,6,5,4,3,2,1,15,14,0,13,12,11,10,9,7]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
