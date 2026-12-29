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

-- Estimated work 174
theorem pay5_1008 : Group ([[2,1,5,0,6,4,3]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[3,2,6,1,0,7,5,4],
    [4,3,7,1,0,8,6,5,2],
    [4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4],
    [3,2,7,1,0,8,6,4,5],
    [3,2,6,1,7,0,5,4],
    [4,3,7,1,8,0,6,5,2],
    [4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4],
    [3,2,7,1,8,0,6,4,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 248
theorem pay5_1009 : Group ([[3,2,6,1,0,7,5,4],
    [4,3,7,1,0,8,6,5,2]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 152
theorem pay5_1010 : Group ([[4,2,7,1,0,8,6,5,3]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[5,3,8,2,1,0,9,7,6,4],
    [6,3,9,2,1,0,10,8,7,5,4],
    [6,3,9,2,1,0,10,8,7,4,5],
    [5,3,9,2,1,0,10,8,7,4,6],
    [5,3,8,2,1,9,0,7,6,4],
    [6,3,9,2,1,10,0,8,7,5,4],
    [6,3,9,2,1,10,0,8,7,4,5],
    [5,3,9,2,1,10,0,8,7,4,6],
    [5,2,8,1,0,9,7,6,3,4],
    [4,2,8,1,0,9,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 230
theorem pay5_1011 : Group ([[5,3,8,2,1,0,9,7,6,4],
    [6,3,9,2,1,0,10,8,7,5,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 287
theorem pay5_1012 : Group ([[6,3,9,2,1,0,10,8,7,4,5],
    [5,3,9,2,1,0,10,8,7,4,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 232
theorem pay5_1013 : Group ([[5,3,8,2,1,9,0,7,6,4],
    [6,3,9,2,1,10,0,8,7,5,4],
    [6,3,9,2,1,10,0,8,7,4,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
