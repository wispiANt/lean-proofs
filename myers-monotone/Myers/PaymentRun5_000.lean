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

-- Estimated work 100
theorem pay5_0000 : Group ([[1,0,3,2],
    [1,3,0,2],
    [1,0,4,3,2]] : List (List ℕ)) (run 5 14 2 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 89
theorem pay5_0001 : Group ([[1,3,0,4,2]] : List (List ℕ)) (Word.level 5 2 (Word.maxSize 5 3) 14 (Word.listed [[3,5,1,0,6,4,2],
    [2,5,1,0,6,4,3],
    [3,5,1,6,0,4,2],
    [2,5,1,6,0,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 189
theorem pay5_0002 : Group ([[3,5,1,0,6,4,2]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[5,7,2,1,0,8,6,3,4],
    [4,7,2,1,0,8,6,3,5],
    [5,7,2,1,8,0,6,3,4],
    [4,7,2,1,8,0,6,3,5],
    [4,6,1,0,7,5,2,3],
    [3,6,1,0,7,5,2,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 250
theorem pay5_0003 : Group ([[5,7,2,1,0,8,6,3,4],
    [4,7,2,1,0,8,6,3,5],
    [5,7,2,1,8,0,6,3,4],
    [4,7,2,1,8,0,6,3,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 311
theorem pay5_0004 : Group ([[4,6,1,0,7,5,2,3],
    [3,6,1,0,7,5,2,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 385
theorem pay5_0005 : Group ([[2,5,1,0,6,4,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
