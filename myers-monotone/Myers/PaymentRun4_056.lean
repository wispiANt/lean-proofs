module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 191
theorem pay4_0336 : Group ([[2,1,0,6,5,4,3]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[3,2,1,7,6,0,5,4],
    [4,3,1,8,7,0,6,2,5],
    [4,2,1,8,7,0,6,5,3],
    [3,2,1,8,7,0,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 303
theorem pay4_0337 : Group ([[3,2,1,7,6,0,5,4],
    [4,3,1,8,7,0,6,2,5],
    [4,2,1,8,7,0,6,5,3],
    [3,2,1,8,7,0,6,5,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 37
theorem pay4_0338 : Group ([[2,1,5,0,4,3]] : List (List ℕ)) (Word.level 4 2 (Word.maxSize 4 3) 8 (Word.listed [[2,1,5,0,4,3],
    [3,2,6,0,5,1,4],
    [3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3],
    [2,1,5,0,6,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 162
theorem pay4_0339 : Group ([[2,1,5,0,4,3]] : List (List ℕ)) (run 4 8 3 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 154
theorem pay4_0340 : Group ([[3,2,6,0,5,1,4]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[4,2,7,0,6,1,5,3],
    [3,2,7,0,6,1,5,4],
    [4,2,7,0,6,8,1,5,3],
    [3,2,7,0,6,8,1,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 302
theorem pay4_0341 : Group ([[4,2,7,0,6,1,5,3],
    [3,2,7,0,6,1,5,4],
    [4,2,7,0,6,8,1,5,3],
    [3,2,7,0,6,8,1,5,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
