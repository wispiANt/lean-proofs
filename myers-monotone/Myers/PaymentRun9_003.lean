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

-- Estimated work 385
theorem pay9_0018 : Group ([[6,3,2,1,0,10,9,8,7,4,5],
    [5,3,2,1,0,10,9,8,7,4,6]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 68
theorem pay9_0019 : Group ([[4,3,2,1,0,9,8,7,6,5]] : List (List ℕ)) (Word.level 9 4 (Word.maxSize 9 5) 11 (Word.listed [[4,3,2,1,0,9,8,7,6,5],
    [5,4,3,2,1,0,10,9,8,7,6],
    [6,4,3,2,1,0,11,10,9,8,7,5],
    [5,4,3,2,1,0,11,10,9,8,7,6],
    [5,4,3,2,1,10,0,9,8,7,6],
    [6,4,3,2,1,11,0,10,9,8,7,5],
    [5,4,3,2,1,11,0,10,9,8,7,6],
    [5,4,2,1,0,10,9,8,7,3,6],
    [5,3,2,1,0,10,9,8,7,6,4],
    [4,3,2,1,0,10,9,8,7,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 373
theorem pay9_0020 : Group ([[4,3,2,1,0,9,8,7,6,5],
    [5,4,3,2,1,0,10,9,8,7,6]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 88
theorem pay9_0021 : Group ([[6,4,3,2,1,0,11,10,9,8,7,5]] : List (List ℕ)) (Word.level 9 5 (Word.maxSize 9 6) 11 (Word.listed [[6,4,3,2,1,0,11,10,9,8,7,5],
    [7,5,4,3,2,1,0,12,11,10,9,8,6],
    [7,5,4,3,2,1,12,0,11,10,9,8,6],
    [7,5,3,2,1,0,12,11,10,9,8,4,6],
    [7,4,3,2,1,0,12,11,10,9,8,5,6],
    [6,4,3,2,1,0,12,11,10,9,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 379
theorem pay9_0022 : Group ([[6,4,3,2,1,0,11,10,9,8,7,5]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 308
theorem pay9_0023 : Group ([[7,5,4,3,2,1,0,12,11,10,9,8,6]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
