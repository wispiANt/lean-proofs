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

-- Estimated work 223
theorem pay9_0906 : Group ([[3,2,1,8,0,7,6,5,4]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 382
theorem pay9_0907 : Group ([[3,2,0,6,5,1,4],
    [3,1,0,6,5,4,2],
    [2,1,0,6,5,4,3]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 37
theorem pay9_0908 : Group ([[2,1,5,0,4,3]] : List (List ℕ)) (Word.level 9 2 (Word.maxSize 9 3) 11 (Word.listed [[2,1,5,0,4,3],
    [3,2,6,0,5,1,4],
    [3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3],
    [2,1,5,0,6,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 241
theorem pay9_0909 : Group ([[2,1,5,0,4,3],
    [3,2,6,0,5,1,4]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 380
theorem pay9_0910 : Group ([[3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 141
theorem pay9_0911 : Group ([[2,1,5,0,6,4,3]] : List (List ℕ)) (Word.level 9 3 (Word.maxSize 9 4) 11 (Word.listed [[4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4],
    [4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
