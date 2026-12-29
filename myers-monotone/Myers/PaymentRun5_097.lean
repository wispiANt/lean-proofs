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

-- Estimated work 188
theorem pay5_0582 : Group ([[7,6,3,2,1,12,0,11,10,9,4,5,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 238
theorem pay5_0583 : Group ([[7,6,3,2,1,12,0,11,10,9,4,8,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 290
theorem pay5_0584 : Group ([[7,5,3,2,1,12,0,11,10,9,4,8,6]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[7,5,3,2,1,12,0,11,10,9,4,8,6],
    [8,6,3,2,1,13,0,12,11,10,4,9,7,5],
    [8,5,3,2,1,13,0,12,11,10,4,9,7,6],
    [8,5,3,2,1,13,0,12,11,10,4,9,6,7],
    [7,5,3,2,1,13,0,12,11,10,4,9,6,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay5_0585 : Group ([[7,5,3,2,1,12,0,11,10,9,4,8,6],
    [8,6,3,2,1,13,0,12,11,10,4,9,7,5],
    [8,5,3,2,1,13,0,12,11,10,4,9,7,6],
    [8,5,3,2,1,13,0,12,11,10,4,9,6,7],
    [7,5,3,2,1,13,0,12,11,10,4,9,6,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 330
theorem pay5_0586 : Group ([[6,5,3,2,1,12,0,11,10,9,4,8,7]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[6,5,3,2,1,12,0,11,10,9,4,8,7],
    [7,6,3,2,1,13,0,12,11,10,4,9,8,5],
    [7,5,3,2,1,13,0,12,11,10,4,9,8,6],
    [6,5,3,2,1,13,0,12,11,10,4,9,8,7],
    [6,5,3,2,1,13,0,12,11,10,4,9,7,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay5_0587 : Group ([[6,5,3,2,1,12,0,11,10,9,4,8,7],
    [7,6,3,2,1,13,0,12,11,10,4,9,8,5],
    [7,5,3,2,1,13,0,12,11,10,4,9,8,6],
    [6,5,3,2,1,13,0,12,11,10,4,9,8,7],
    [6,5,3,2,1,13,0,12,11,10,4,9,7,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
