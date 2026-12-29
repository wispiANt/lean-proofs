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

-- Estimated work 213
theorem pay5_0042 : Group ([[4,2,1,0,8,7,6,3,5]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[5,3,2,1,9,8,0,7,4,6],
    [6,3,2,1,10,9,0,8,5,7,4],
    [6,3,2,1,10,9,0,8,4,7,5],
    [5,3,2,1,10,9,0,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 255
theorem pay5_0043 : Group ([[5,3,2,1,9,8,0,7,4,6],
    [6,3,2,1,10,9,0,8,5,7,4],
    [6,3,2,1,10,9,0,8,4,7,5],
    [5,3,2,1,10,9,0,8,4,7,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 73
theorem pay5_0044 : Group ([[4,2,1,0,8,7,5,6,3]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 84
theorem pay5_0045 : Group ([[3,2,1,0,7,6,5,4]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[3,2,1,0,7,6,5,4],
    [4,3,2,1,0,8,7,6,5],
    [5,4,2,1,0,9,8,7,3,6],
    [5,3,2,1,0,9,8,7,6,4],
    [4,3,2,1,0,9,8,7,6,5],
    [4,3,2,1,8,0,7,6,5],
    [5,4,2,1,9,0,8,7,3,6],
    [5,3,2,1,9,0,8,7,6,4],
    [4,3,2,1,9,0,8,7,6,5],
    [4,3,2,0,8,7,6,1,5],
    [4,3,1,0,8,7,6,2,5],
    [4,2,1,0,8,7,6,5,3],
    [3,2,1,0,8,7,6,5,4],
    [3,2,1,0,8,7,5,6,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 295
theorem pay5_0046 : Group ([[3,2,1,0,7,6,5,4]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[5,4,2,1,9,8,0,7,6,3],
    [6,5,2,1,10,9,0,8,7,3,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 170
theorem pay5_0047 : Group ([[5,4,2,1,9,8,0,7,6,3],
    [6,5,2,1,10,9,0,8,7,3,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
