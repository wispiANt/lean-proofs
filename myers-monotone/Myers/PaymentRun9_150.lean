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

-- Estimated work 49
theorem pay9_0900 : Group ([[4,2,1,7,0,6,5,3]] : List (List ℕ)) (Word.level 9 3 (Word.maxSize 9 4) 11 (Word.listed [[4,2,1,7,0,6,5,3],
    [5,3,1,8,0,7,6,2,4],
    [5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 334
theorem pay9_0901 : Group ([[4,2,1,7,0,6,5,3],
    [5,3,1,8,0,7,6,2,4]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 359
theorem pay9_0902 : Group ([[5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 49
theorem pay9_0903 : Group ([[3,2,1,7,0,6,5,4]] : List (List ℕ)) (Word.level 9 3 (Word.maxSize 9 4) 11 (Word.listed [[3,2,1,7,0,6,5,4],
    [4,3,1,8,0,7,6,2,5],
    [4,2,1,8,0,7,6,5,3],
    [3,2,1,8,0,7,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 372
theorem pay9_0904 : Group ([[3,2,1,7,0,6,5,4],
    [4,3,1,8,0,7,6,2,5]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 226
theorem pay9_0905 : Group ([[4,2,1,8,0,7,6,5,3]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
