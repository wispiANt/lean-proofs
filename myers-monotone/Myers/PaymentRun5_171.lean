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

-- Estimated work 154
theorem pay5_1026 : Group ([[4,6,1,0,7,2,5,3]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 335
theorem pay5_1027 : Group ([[3,6,1,0,7,2,5,4],
    [4,6,1,0,7,8,2,5,3],
    [3,6,1,0,7,8,2,5,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 140
theorem pay5_1028 : Group ([[3,5,1,6,0,2,4]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[4,6,1,7,0,2,5,3],
    [3,6,1,7,0,2,5,4],
    [3,5,1,6,7,0,2,4],
    [4,6,1,7,8,0,2,5,3],
    [3,6,1,7,8,0,2,5,4],
    [3,6,1,7,8,0,2,4,5],
    [3,5,1,6,0,7,2,4],
    [4,6,1,7,0,8,2,5,3],
    [3,6,1,7,0,8,2,5,4],
    [3,6,1,7,0,8,2,4,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 410
theorem pay5_1029 : Group ([[4,6,1,7,0,2,5,3],
    [3,6,1,7,0,2,5,4],
    [3,5,1,6,7,0,2,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 400
theorem pay5_1030 : Group ([[4,6,1,7,8,0,2,5,3]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 387
theorem pay5_1031 : Group ([[3,6,1,7,8,0,2,5,4],
    [3,6,1,7,8,0,2,4,5],
    [3,5,1,6,0,7,2,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
