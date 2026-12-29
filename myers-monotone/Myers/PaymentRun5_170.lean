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

-- Estimated work 286
theorem pay5_1020 : Group ([[3,2,7,1,0,8,6,4,5],
    [3,2,6,1,7,0,5,4],
    [4,3,7,1,8,0,6,5,2]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 388
theorem pay5_1021 : Group ([[4,2,7,1,8,0,6,5,3]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 300
theorem pay5_1022 : Group ([[3,2,7,1,8,0,6,5,4],
    [3,2,7,1,8,0,6,4,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 37
theorem pay5_1023 : Group ([[2,4,0,5,1,3]] : List (List ℕ)) (Word.level 5 2 (Word.maxSize 5 3) 14 (Word.listed [[2,4,0,5,1,3],
    [3,5,1,0,6,2,4],
    [3,5,1,6,0,2,4],
    [3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 144
theorem pay5_1024 : Group ([[2,4,0,5,1,3]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 100
theorem pay5_1025 : Group ([[3,5,1,0,6,2,4]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[4,6,1,0,7,2,5,3],
    [3,6,1,0,7,2,5,4],
    [4,6,1,0,7,8,2,5,3],
    [3,6,1,0,7,8,2,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
