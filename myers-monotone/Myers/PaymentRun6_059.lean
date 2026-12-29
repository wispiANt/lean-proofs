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
theorem pay6_0354 : Group ([[3,2,0,6,5,1,4],
    [3,1,0,6,5,4,2],
    [2,1,0,6,5,4,3]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 37
theorem pay6_0355 : Group ([[2,1,5,0,4,3]] : List (List ℕ)) (Word.level 6 2 (Word.maxSize 6 3) 8 (Word.listed [[2,1,5,0,4,3],
    [3,2,6,0,5,1,4],
    [3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3],
    [2,1,5,0,6,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 241
theorem pay6_0356 : Group ([[2,1,5,0,4,3],
    [3,2,6,0,5,1,4]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 380
theorem pay6_0357 : Group ([[3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 141
theorem pay6_0358 : Group ([[2,1,5,0,6,4,3]] : List (List ℕ)) (Word.level 6 3 (Word.maxSize 6 4) 8 (Word.listed [[4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4],
    [4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 299
theorem pay6_0359 : Group ([[4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
