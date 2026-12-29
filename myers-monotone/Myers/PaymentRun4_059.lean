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

-- Estimated work 382
theorem pay4_0354 : Group ([[5,3,9,2,1,0,10,8,7,4,6]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[6,3,10,2,1,0,11,9,8,4,7,5],
    [5,3,10,2,1,0,11,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay4_0355 : Group ([[6,3,10,2,1,0,11,9,8,4,7,5],
    [5,3,10,2,1,0,11,9,8,4,7,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 276
theorem pay4_0356 : Group ([[5,3,8,2,1,9,0,7,6,4],
    [6,3,9,2,1,10,0,8,7,5,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 179
theorem pay4_0357 : Group ([[6,3,9,2,1,10,0,8,7,4,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 316
theorem pay4_0358 : Group ([[5,3,9,2,1,10,0,8,7,4,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 268
theorem pay4_0359 : Group ([[5,2,8,1,0,9,7,6,3,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
