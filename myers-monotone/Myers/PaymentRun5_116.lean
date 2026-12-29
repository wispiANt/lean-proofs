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

-- Estimated work 240
theorem pay5_0696 : Group ([[6,5,4,3,2,14,1,13,0,12,11,9,10,8,7],
    [6,5,4,3,2,14,1,13,0,12,11,9,10,7,8],
    [6,5,4,3,2,13,1,12,11,0,10,8,9,7],
    [7,6,4,3,2,14,1,13,12,0,11,9,10,8,5],
    [7,5,4,3,2,14,1,13,12,0,11,9,10,8,6],
    [6,5,4,3,2,14,1,13,12,0,11,9,10,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0697 : Group ([[6,5,4,3,2,14,1,13,12,0,11,9,10,7,8],
    [6,5,4,2,1,13,0,12,11,10,8,9,3,7],
    [6,5,3,2,1,13,0,12,11,10,8,9,7,4],
    [6,4,3,2,1,13,0,12,11,10,8,9,7,5],
    [5,4,3,2,1,13,0,12,11,10,8,9,7,6],
    [5,4,3,2,1,13,0,12,11,10,8,9,6,7],
    [5,4,3,2,1,13,0,12,11,10,7,9,8,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 345
theorem pay5_0698 : Group ([[5,4,3,2,1,12,0,11,10,8,7,9,6]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[7,5,4,3,2,14,1,0,13,12,10,9,11,8,6],
    [6,5,4,3,2,14,1,0,13,12,10,9,11,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay5_0699 : Group ([[7,5,4,3,2,14,1,0,13,12,10,9,11,8,6],
    [6,5,4,3,2,14,1,0,13,12,10,9,11,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 181
theorem pay5_0700 : Group ([[5,4,3,2,1,11,0,10,9,7,8,6],
    [5,4,3,1,0,10,9,8,7,2,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 227
theorem pay5_0701 : Group ([[5,4,2,1,0,10,9,8,7,3,6]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[6,5,3,2,1,11,10,0,9,8,4,7],
    [7,6,3,2,1,12,11,0,10,9,4,8,5],
    [7,5,3,2,1,12,11,0,10,9,4,8,6],
    [6,5,3,2,1,12,11,0,10,9,4,8,7],
    [6,5,2,1,0,11,10,9,8,3,7,4],
    [6,4,2,1,0,11,10,9,8,3,7,5],
    [5,4,2,1,0,11,10,9,8,3,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
