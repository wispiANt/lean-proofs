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

-- Estimated work 331
theorem pay5_0012 : Group ([[3,2,1,0,6,5,4]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 84
theorem pay5_0013 : Group ([[4,2,1,0,7,6,5,3]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[4,2,1,0,7,6,5,3],
    [5,3,2,1,0,8,7,6,4],
    [6,4,2,1,0,9,8,7,3,5],
    [5,3,2,1,8,0,7,6,4],
    [6,4,2,1,9,0,8,7,3,5],
    [5,3,2,0,8,7,6,1,4],
    [5,3,1,0,8,7,6,2,4],
    [5,2,1,0,8,7,6,3,4],
    [4,2,1,0,8,7,6,3,5],
    [4,2,1,0,8,7,5,6,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 285
theorem pay5_0014 : Group ([[4,2,1,0,7,6,5,3]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[6,3,2,1,9,8,0,7,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 189
theorem pay5_0015 : Group ([[6,3,2,1,9,8,0,7,5,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 348
theorem pay5_0016 : Group ([[5,3,2,1,0,8,7,6,4]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[7,5,3,2,1,0,10,9,8,6,4],
    [7,4,3,2,1,0,10,9,8,6,5],
    [7,4,3,2,1,0,10,9,8,5,6],
    [6,4,3,2,1,0,10,9,8,5,7],
    [7,4,3,2,1,0,11,10,9,6,8,5],
    [7,5,3,2,1,10,0,9,8,6,4],
    [7,4,3,2,1,10,0,9,8,6,5],
    [7,4,3,2,1,10,0,9,8,5,6],
    [6,4,3,2,1,10,0,9,8,5,7],
    [7,4,3,2,1,11,0,10,9,6,8,5],
    [6,4,2,1,0,9,8,7,5,3],
    [7,4,2,1,0,10,9,8,6,3,5],
    [7,4,2,1,0,10,9,8,5,3,6],
    [6,4,2,1,0,10,9,8,5,3,7],
    [6,3,2,1,0,9,8,7,5,4],
    [6,3,2,1,0,9,8,7,4,5],
    [5,3,2,1,0,9,8,7,4,6],
    [6,3,2,1,0,10,9,8,5,7,4],
    [6,3,2,1,0,10,9,8,4,7,5],
    [5,3,2,1,0,10,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 340
theorem pay5_0017 : Group ([[7,5,3,2,1,0,10,9,8,6,4],
    [7,4,3,2,1,0,10,9,8,6,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
