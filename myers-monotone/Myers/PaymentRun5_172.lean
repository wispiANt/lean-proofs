module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentThin

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 304
theorem pay5_1032 : Group ([[4,6,1,7,0,8,2,5,3]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 192
theorem pay5_1033 : Group ([[3,6,1,7,0,8,2,5,4],
    [3,6,1,7,0,8,2,4,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 310
theorem pay5_1034 : Group ([[3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 241
theorem pay5_1035 : Group ([[2,4,0,6,1,5,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 47
theorem pay5_1036 : Group ([[2,4,5,0,1,3]] : List (List ℕ)) (Word.level 5 2 (Word.maxSize 5 3) 14 (Word.listed [[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3],
    [2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 418
theorem pay5_1037 : Group ([[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
