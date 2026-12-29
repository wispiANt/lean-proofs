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

-- Estimated work 363
theorem pay5_0204 : Group ([[8,5,3,2,1,12,0,11,10,9,7,4,6]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[9,6,4,3,2,13,1,0,12,11,10,8,5,7],
    [10,7,4,3,2,14,1,0,13,12,11,9,6,5,8],
    [9,6,4,3,2,14,1,0,13,12,10,8,5,11,7],
    [9,6,4,3,2,13,1,12,0,11,10,8,5,7],
    [9,6,4,3,2,13,1,12,11,0,10,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay5_0205 : Group ([[9,6,4,3,2,13,1,0,12,11,10,8,5,7],
    [10,7,4,3,2,14,1,0,13,12,11,9,6,5,8],
    [9,6,4,3,2,14,1,0,13,12,10,8,5,11,7],
    [9,6,4,3,2,13,1,12,0,11,10,8,5,7],
    [9,6,4,3,2,13,1,12,11,0,10,8,5,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 303
theorem pay5_0206 : Group ([[8,5,3,2,1,12,0,11,10,9,6,4,7]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[9,6,4,3,2,13,1,0,12,11,10,7,5,8],
    [10,6,4,3,2,14,1,0,13,12,11,8,5,9,7],
    [9,6,4,3,2,13,1,12,0,11,10,7,5,8],
    [10,6,4,3,2,14,1,13,0,12,11,8,5,9,7],
    [9,5,3,2,1,13,0,12,11,10,7,4,8,6],
    [9,5,3,2,1,13,0,12,11,10,6,4,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay5_0207 : Group ([[9,6,4,3,2,13,1,0,12,11,10,7,5,8],
    [10,6,4,3,2,14,1,0,13,12,11,8,5,9,7],
    [9,6,4,3,2,13,1,12,0,11,10,7,5,8],
    [10,6,4,3,2,14,1,13,0,12,11,8,5,9,7],
    [9,5,3,2,1,13,0,12,11,10,7,4,8,6],
    [9,5,3,2,1,13,0,12,11,10,6,4,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 400
theorem pay5_0208 : Group ([[7,5,3,2,1,12,0,11,10,9,6,4,8]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,6,4,3,2,13,1,0,12,11,10,7,5,9],
    [9,7,4,3,2,14,1,0,13,12,11,8,5,10,6],
    [9,6,4,3,2,14,1,0,13,12,11,8,5,10,7],
    [9,6,4,3,2,14,1,0,13,12,11,7,5,10,8],
    [8,6,4,3,2,14,1,0,13,12,11,7,5,10,9],
    [8,6,4,3,2,13,1,12,0,11,10,7,5,9],
    [9,7,4,3,2,14,1,13,0,12,11,8,5,10,6],
    [9,6,4,3,2,14,1,13,0,12,11,8,5,10,7],
    [9,6,4,3,2,14,1,13,0,12,11,7,5,10,8],
    [8,6,4,3,2,14,1,13,0,12,11,7,5,10,9],
    [9,6,4,3,2,14,1,13,12,0,11,8,5,10,7],
    [8,6,3,2,1,13,0,12,11,10,7,4,9,5],
    [8,5,3,2,1,13,0,12,11,10,7,4,9,6],
    [8,5,3,2,1,13,0,12,11,10,6,4,9,7],
    [7,5,3,2,1,13,0,12,11,10,6,4,9,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 280
theorem pay5_0209 : Group ([[8,6,4,3,2,13,1,0,12,11,10,7,5,9],
    [9,7,4,3,2,14,1,0,13,12,11,8,5,10,6],
    [9,6,4,3,2,14,1,0,13,12,11,8,5,10,7],
    [9,6,4,3,2,14,1,0,13,12,11,7,5,10,8],
    [8,6,4,3,2,14,1,0,13,12,11,7,5,10,9],
    [8,6,4,3,2,13,1,12,0,11,10,7,5,9],
    [9,7,4,3,2,14,1,13,0,12,11,8,5,10,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
