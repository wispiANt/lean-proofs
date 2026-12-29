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

-- Estimated work 100
theorem pay9_0000 : Group ([[1,0,3,2],
    [1,3,0,2],
    [1,0,4,3,2]] : List (List ℕ)) (run 9 11 2 9) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 89
theorem pay9_0001 : Group ([[1,3,0,4,2]] : List (List ℕ)) (Word.level 9 2 (Word.maxSize 9 3) 11 (Word.listed [[3,5,1,0,6,4,2],
    [2,5,1,0,6,4,3],
    [3,5,1,6,0,4,2],
    [2,5,1,6,0,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 271
theorem pay9_0002 : Group ([[3,5,1,0,6,4,2],
    [2,5,1,0,6,4,3]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 263
theorem pay9_0003 : Group ([[3,5,1,6,0,4,2],
    [2,5,1,6,0,4,3]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 352
theorem pay9_0004 : Group ([[1,3,4,0,2],
    [1,4,0,3,2],
    [2,0,4,1,3],
    [2,0,4,3,1],
    [2,1,0,4,3],
    [2,1,4,0,3]] : List (List ℕ)) (run 9 11 2 9) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 47
theorem pay9_0005 : Group ([[2,1,0,5,4,3]] : List (List ℕ)) (Word.level 9 2 (Word.maxSize 9 3) 11 (Word.listed [[2,1,0,5,4,3],
    [3,2,1,0,6,5,4],
    [4,2,1,0,7,6,5,3],
    [3,2,1,0,7,6,5,4],
    [3,2,1,6,0,5,4],
    [4,2,1,7,0,6,5,3],
    [3,2,1,7,0,6,5,4],
    [3,2,0,6,5,1,4],
    [3,1,0,6,5,4,2],
    [2,1,0,6,5,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
