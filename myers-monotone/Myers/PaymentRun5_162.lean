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

-- Estimated work 246
theorem pay5_0972 : Group ([[6,3,2,9,1,0,8,7,5,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 219
theorem pay5_0973 : Group ([[5,3,2,8,0,7,6,1,4],
    [5,3,1,8,0,7,6,2,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 399
theorem pay5_0974 : Group ([[5,2,1,8,0,7,6,3,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 252
theorem pay5_0975 : Group ([[4,2,1,8,0,7,6,3,5]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[5,3,2,9,1,0,8,7,4,6],
    [6,3,2,10,1,0,9,8,5,7,4],
    [6,3,2,10,1,0,9,8,4,7,5],
    [5,3,2,10,1,0,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 322
theorem pay5_0976 : Group ([[5,3,2,9,1,0,8,7,4,6],
    [6,3,2,10,1,0,9,8,5,7,4],
    [6,3,2,10,1,0,9,8,4,7,5],
    [5,3,2,10,1,0,9,8,4,7,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 91
theorem pay5_0977 : Group ([[4,2,1,8,0,7,5,6,3]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
