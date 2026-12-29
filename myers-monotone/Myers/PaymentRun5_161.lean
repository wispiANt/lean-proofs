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

-- Estimated work 196
theorem pay5_0966 : Group ([[5,4,3,1,10,9,0,8,7,2,6],
    [5,4,2,1,10,9,0,8,7,3,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 400
theorem pay5_0967 : Group ([[5,3,2,1,10,9,0,8,7,6,4],
    [4,3,2,1,10,9,0,8,7,6,5],
    [4,3,2,1,10,9,0,8,6,7,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 73
theorem pay5_0968 : Group ([[3,2,1,0,8,7,5,6,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 254
theorem pay5_0969 : Group ([[3,2,1,6,0,5,4]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 49
theorem pay5_0970 : Group ([[4,2,1,7,0,6,5,3]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[4,2,1,7,0,6,5,3],
    [5,3,2,8,0,7,6,1,4],
    [5,3,1,8,0,7,6,2,4],
    [5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5],
    [4,2,1,8,0,7,5,6,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 340
theorem pay5_0971 : Group ([[4,2,1,7,0,6,5,3]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[6,3,2,9,1,0,8,7,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
