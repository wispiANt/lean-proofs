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

-- Estimated work 347
theorem pay5_0984 : Group ([[6,4,2,10,1,0,9,8,7,3,5],
    [6,3,2,10,1,0,9,8,7,4,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 308
theorem pay5_0985 : Group ([[5,3,2,10,1,0,9,8,7,4,6],
    [5,3,2,10,1,0,9,8,6,7,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 317
theorem pay5_0986 : Group ([[5,3,2,9,1,8,0,7,6,4],
    [6,4,2,10,1,9,0,8,7,3,5],
    [6,3,2,10,1,9,0,8,7,4,5],
    [5,3,2,10,1,9,0,8,7,4,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 284
theorem pay5_0987 : Group ([[3,2,1,8,0,7,6,5,4]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[4,3,2,9,1,0,8,7,6,5],
    [5,4,3,10,1,0,9,8,7,2,6],
    [5,4,2,10,1,0,9,8,7,3,6],
    [5,3,2,10,1,0,9,8,7,6,4],
    [4,3,2,10,1,0,9,8,7,6,5],
    [4,3,2,10,1,0,9,8,6,7,5],
    [4,3,2,9,1,8,0,7,6,5],
    [5,4,2,10,1,9,0,8,7,3,6],
    [5,3,2,10,1,9,0,8,7,6,4],
    [4,3,2,10,1,9,0,8,7,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 361
theorem pay5_0988 : Group ([[4,3,2,9,1,0,8,7,6,5],
    [5,4,3,10,1,0,9,8,7,2,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 378
theorem pay5_0989 : Group ([[5,4,2,10,1,0,9,8,7,3,6],
    [5,3,2,10,1,0,9,8,7,6,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
