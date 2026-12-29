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

-- Estimated work 410
theorem pay4_0384 : Group ([[4,6,1,7,0,2,5,3],
    [3,6,1,7,0,2,5,4],
    [3,5,1,6,7,0,2,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 224
theorem pay4_0385 : Group ([[4,6,1,7,8,0,2,5,3]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,7,1,8,9,0,2,6,3,4],
    [4,7,1,8,9,0,2,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 284
theorem pay4_0386 : Group ([[5,7,1,8,9,0,2,6,3,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 304
theorem pay4_0387 : Group ([[4,7,1,8,9,0,2,6,3,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 387
theorem pay4_0388 : Group ([[3,6,1,7,8,0,2,5,4],
    [3,6,1,7,8,0,2,4,5],
    [3,5,1,6,0,7,2,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 170
theorem pay4_0389 : Group ([[4,6,1,7,0,8,2,5,3]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,7,1,8,0,9,2,6,3,4],
    [4,7,1,8,0,9,2,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
