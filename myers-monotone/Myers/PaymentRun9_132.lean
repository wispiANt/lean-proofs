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

-- Estimated work 302
theorem pay9_0792 : Group ([[8,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,10,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 202
theorem pay9_0793 : Group ([[7,6,5,4,3,2,1,0,16,15,14,13,12,11,9,10,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 127
theorem pay9_0794 : Group ([[7,6,5,4,3,2,1,14,0,13,12,11,10,9,8]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[8,7,5,4,3,2,1,15,0,14,13,12,11,10,9,6],
    [9,8,5,4,3,2,1,16,0,15,14,13,12,11,10,6,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 348
theorem pay9_0795 : Group ([[8,7,5,4,3,2,1,15,0,14,13,12,11,10,9,6]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 333
theorem pay9_0796 : Group ([[9,8,5,4,3,2,1,16,0,15,14,13,12,11,10,6,7]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 64
theorem pay9_0797 : Group ([[8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7],
    [9,7,6,4,3,2,1,16,0,15,14,13,12,11,10,5,8],
    [9,7,5,4,3,2,1,16,0,15,14,13,12,11,10,6,8],
    [9,6,5,4,3,2,1,16,0,15,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,7,9],
    [8,6,5,4,3,2,1,16,0,15,14,13,12,11,9,10,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
