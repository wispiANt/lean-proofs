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

-- Estimated work 84
theorem pay9_0012 : Group ([[3,2,1,0,7,6,5,4]] : List (List ℕ)) (Word.level 9 3 (Word.maxSize 9 4) 11 (Word.listed [[3,2,1,0,7,6,5,4],
    [4,3,2,1,0,8,7,6,5],
    [5,3,2,1,0,9,8,7,6,4],
    [4,3,2,1,0,9,8,7,6,5],
    [4,3,2,1,8,0,7,6,5],
    [5,3,2,1,9,0,8,7,6,4],
    [4,3,2,1,9,0,8,7,6,5],
    [4,3,1,0,8,7,6,2,5],
    [4,2,1,0,8,7,6,5,3],
    [3,2,1,0,8,7,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 316
theorem pay9_0013 : Group ([[3,2,1,0,7,6,5,4],
    [4,3,2,1,0,8,7,6,5]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 68
theorem pay9_0014 : Group ([[5,3,2,1,0,9,8,7,6,4]] : List (List ℕ)) (Word.level 9 4 (Word.maxSize 9 5) 11 (Word.listed [[5,3,2,1,0,9,8,7,6,4],
    [6,4,3,2,1,0,10,9,8,7,5],
    [6,4,3,2,1,10,0,9,8,7,5],
    [6,4,2,1,0,10,9,8,7,3,5],
    [6,3,2,1,0,10,9,8,7,4,5],
    [5,3,2,1,0,10,9,8,7,4,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 278
theorem pay9_0015 : Group ([[5,3,2,1,0,9,8,7,6,4]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 287
theorem pay9_0016 : Group ([[6,4,3,2,1,0,10,9,8,7,5]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 312
theorem pay9_0017 : Group ([[6,4,3,2,1,10,0,9,8,7,5],
    [6,4,2,1,0,10,9,8,7,3,5]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
