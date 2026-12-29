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

-- Estimated work 334
theorem pay6_0348 : Group ([[4,2,1,7,0,6,5,3],
    [5,3,1,8,0,7,6,2,4]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 359
theorem pay6_0349 : Group ([[5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 49
theorem pay6_0350 : Group ([[3,2,1,7,0,6,5,4]] : List (List ℕ)) (Word.level 6 3 (Word.maxSize 6 4) 8 (Word.listed [[3,2,1,7,0,6,5,4],
    [4,3,1,8,0,7,6,2,5],
    [4,2,1,8,0,7,6,5,3],
    [3,2,1,8,0,7,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 372
theorem pay6_0351 : Group ([[3,2,1,7,0,6,5,4],
    [4,3,1,8,0,7,6,2,5]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 226
theorem pay6_0352 : Group ([[4,2,1,8,0,7,6,5,3]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 223
theorem pay6_0353 : Group ([[3,2,1,8,0,7,6,5,4]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
