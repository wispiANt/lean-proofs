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

-- Estimated work 418
theorem pay4_0396 : Group ([[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3]] : List (List ℕ)) (run 4 8 3 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 174
theorem pay4_0397 : Group ([[2,4,5,6,0,1,3]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[3,5,6,7,0,1,4,2],
    [4,6,7,8,0,1,5,2,3],
    [3,6,7,8,0,1,5,2,4],
    [3,6,7,8,0,1,4,2,5],
    [2,5,6,7,0,1,4,3],
    [2,5,6,7,0,1,3,4],
    [2,5,6,7,8,0,1,3,4],
    [2,5,6,7,0,8,1,3,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 394
theorem pay4_0398 : Group ([[3,5,6,7,0,1,4,2],
    [4,6,7,8,0,1,5,2,3],
    [3,6,7,8,0,1,5,2,4],
    [3,6,7,8,0,1,4,2,5]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 207
theorem pay4_0399 : Group ([[2,5,6,7,0,1,4,3]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 303
theorem pay4_0400 : Group ([[2,5,6,7,0,1,3,4],
    [2,5,6,7,8,0,1,3,4],
    [2,5,6,7,0,8,1,3,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 92
theorem pay4_0401 : Group ([[2,4,5,0,6,1,3]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[3,5,6,0,7,1,4,2],
    [4,6,7,0,8,1,5,2,3],
    [3,6,7,0,8,1,5,2,4],
    [3,6,7,0,8,1,4,2,5],
    [2,5,6,0,7,1,4,3],
    [2,5,6,0,7,1,3,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
