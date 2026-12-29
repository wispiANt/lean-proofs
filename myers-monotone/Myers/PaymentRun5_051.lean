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

-- Estimated work 167
theorem pay5_0306 : Group ([[6,4,3,2,1,12,11,10,0,9,5,8,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 210
theorem pay5_0307 : Group ([[6,3,2,1,0,11,10,9,8,4,7,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 216
theorem pay5_0308 : Group ([[5,3,2,1,0,11,10,9,8,4,7,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 154
theorem pay5_0309 : Group ([[5,3,2,1,0,10,9,8,6,7,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 86
theorem pay5_0310 : Group ([[4,3,2,1,0,9,8,7,6,5]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[4,3,2,1,0,9,8,7,6,5],
    [5,4,3,2,1,0,10,9,8,7,6],
    [6,5,4,2,1,0,11,10,9,8,3,7],
    [6,5,3,2,1,0,11,10,9,8,4,7],
    [6,4,3,2,1,0,11,10,9,8,7,5],
    [5,4,3,2,1,0,11,10,9,8,7,6],
    [5,4,3,2,1,0,11,10,9,7,8,6],
    [5,4,3,2,1,10,0,9,8,7,6],
    [6,5,4,2,1,11,0,10,9,8,3,7],
    [6,5,3,2,1,11,0,10,9,8,4,7],
    [6,4,3,2,1,11,0,10,9,8,7,5],
    [5,4,3,2,1,11,0,10,9,8,7,6],
    [5,4,3,2,1,11,0,10,9,7,8,6],
    [5,4,3,1,0,10,9,8,7,2,6],
    [5,4,2,1,0,10,9,8,7,3,6],
    [5,3,2,1,0,10,9,8,7,6,4],
    [4,3,2,1,0,10,9,8,7,6,5],
    [4,3,2,1,0,10,9,8,6,7,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 383
theorem pay5_0311 : Group ([[4,3,2,1,0,9,8,7,6,5]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[6,5,4,2,1,11,10,0,9,8,7,3],
    [7,6,4,2,1,12,11,0,10,9,8,3,5],
    [6,5,4,2,1,12,11,0,10,9,7,3,8],
    [6,5,3,2,1,11,10,0,9,8,7,4],
    [7,6,3,2,1,12,11,0,10,9,8,4,5],
    [5,4,3,2,1,11,10,0,9,8,6,7],
    [6,5,3,2,1,12,11,0,10,9,7,8,4],
    [6,5,3,2,1,11,10,9,0,8,7,4],
    [7,6,3,2,1,12,11,10,0,9,8,4,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
