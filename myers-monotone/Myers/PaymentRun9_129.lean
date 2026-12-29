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

-- Estimated work 420
theorem pay9_0774 : Group ([[9,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,12,11,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 178
theorem pay9_0775 : Group ([[9,8,7,6,5,4,3,2,20,1,19,0,18,17,16,15,14,13,11,12,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 331
theorem pay9_0776 : Group ([[8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,10,11,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 179
theorem pay9_0777 : Group ([[8,7,6,4,3,2,1,0,16,15,14,13,12,11,10,5,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 315
theorem pay9_0778 : Group ([[8,7,5,4,3,2,1,0,16,15,14,13,12,11,10,6,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 350
theorem pay9_0779 : Group ([[8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 9 8 (Word.maxSize 9 9) 11 (Word.listed [[9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
