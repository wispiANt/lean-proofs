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

-- Estimated work 237
theorem pay5_1014 : Group ([[5,3,9,2,1,10,0,8,7,4,6],
    [5,2,8,1,0,9,7,6,3,4],
    [4,2,8,1,0,9,7,6,3,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 198
theorem pay5_1015 : Group ([[3,2,7,1,0,8,6,5,4]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[4,3,8,2,1,0,9,7,6,5],
    [5,4,9,2,1,0,10,8,7,6,3],
    [5,3,9,2,1,0,10,8,7,6,4],
    [4,3,9,2,1,0,10,8,7,6,5],
    [4,3,9,2,1,0,10,8,7,5,6],
    [4,3,8,2,1,9,0,7,6,5],
    [5,4,9,2,1,10,0,8,7,6,3],
    [5,3,9,2,1,10,0,8,7,6,4],
    [4,3,9,2,1,10,0,8,7,6,5],
    [4,3,9,2,1,10,0,8,7,5,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 205
theorem pay5_1016 : Group ([[4,3,8,2,1,0,9,7,6,5],
    [5,4,9,2,1,0,10,8,7,6,3]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 334
theorem pay5_1017 : Group ([[5,3,9,2,1,0,10,8,7,6,4],
    [4,3,9,2,1,0,10,8,7,6,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 227
theorem pay5_1018 : Group ([[4,3,9,2,1,0,10,8,7,5,6],
    [4,3,8,2,1,9,0,7,6,5],
    [5,4,9,2,1,10,0,8,7,6,3]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 250
theorem pay5_1019 : Group ([[5,3,9,2,1,10,0,8,7,6,4],
    [4,3,9,2,1,10,0,8,7,6,5],
    [4,3,9,2,1,10,0,8,7,5,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
