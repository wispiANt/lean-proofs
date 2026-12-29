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

-- Estimated work 361
theorem pay4_0288 : Group ([[6,3,2,10,1,0,9,8,4,7,5],
    [5,3,2,10,1,0,9,8,4,7,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 91
theorem pay4_0289 : Group ([[4,2,1,8,0,7,5,6,3]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 49
theorem pay4_0290 : Group ([[3,2,1,7,0,6,5,4]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[3,2,1,7,0,6,5,4],
    [4,3,2,8,0,7,6,1,5],
    [4,3,1,8,0,7,6,2,5],
    [4,2,1,8,0,7,6,5,3],
    [3,2,1,8,0,7,6,5,4],
    [3,2,1,8,0,7,5,6,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 351
theorem pay4_0291 : Group ([[3,2,1,7,0,6,5,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,4,2,9,1,0,8,7,6,3],
    [6,5,2,10,1,0,9,8,7,3,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 231
theorem pay4_0292 : Group ([[5,4,2,9,1,0,8,7,6,3]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 288
theorem pay4_0293 : Group ([[6,5,2,10,1,0,9,8,7,3,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
