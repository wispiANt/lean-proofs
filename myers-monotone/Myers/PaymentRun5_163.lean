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

-- Estimated work 49
theorem pay5_0978 : Group ([[3,2,1,7,0,6,5,4]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[3,2,1,7,0,6,5,4],
    [4,3,2,8,0,7,6,1,5],
    [4,3,1,8,0,7,6,2,5],
    [4,2,1,8,0,7,6,5,3],
    [3,2,1,8,0,7,6,5,4],
    [3,2,1,8,0,7,5,6,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 351
theorem pay5_0979 : Group ([[3,2,1,7,0,6,5,4]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[5,4,2,9,1,0,8,7,6,3],
    [6,5,2,10,1,0,9,8,7,3,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 206
theorem pay5_0980 : Group ([[5,4,2,9,1,0,8,7,6,3],
    [6,5,2,10,1,0,9,8,7,3,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 409
theorem pay5_0981 : Group ([[4,3,2,8,0,7,6,1,5],
    [4,3,1,8,0,7,6,2,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 289
theorem pay5_0982 : Group ([[4,2,1,8,0,7,6,5,3]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[5,3,2,9,1,0,8,7,6,4],
    [6,4,3,10,1,0,9,8,7,2,5],
    [6,4,2,10,1,0,9,8,7,3,5],
    [6,3,2,10,1,0,9,8,7,4,5],
    [5,3,2,10,1,0,9,8,7,4,6],
    [5,3,2,10,1,0,9,8,6,7,4],
    [5,3,2,9,1,8,0,7,6,4],
    [6,4,2,10,1,9,0,8,7,3,5],
    [6,3,2,10,1,9,0,8,7,4,5],
    [5,3,2,10,1,9,0,8,7,4,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 413
theorem pay5_0983 : Group ([[5,3,2,9,1,0,8,7,6,4],
    [6,4,3,10,1,0,9,8,7,2,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
