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

-- Estimated work 399
theorem pay4_0330 : Group ([[4,3,2,10,1,0,9,8,6,7,5],
    [4,3,2,9,1,8,0,7,6,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 397
theorem pay4_0331 : Group ([[5,4,2,10,1,9,0,8,7,3,6],
    [5,3,2,10,1,9,0,8,7,6,4],
    [4,3,2,10,1,9,0,8,7,6,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 91
theorem pay4_0332 : Group ([[3,2,1,8,0,7,5,6,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 356
theorem pay4_0333 : Group ([[3,2,0,6,5,1,4]] : List (List ℕ)) (run 4 8 3 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 195
theorem pay4_0334 : Group ([[3,1,0,6,5,4,2]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[4,2,1,7,6,0,5,3],
    [5,3,1,8,7,0,6,2,4],
    [5,2,1,8,7,0,6,3,4],
    [4,2,1,8,7,0,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 356
theorem pay4_0335 : Group ([[4,2,1,7,6,0,5,3],
    [5,3,1,8,7,0,6,2,4],
    [5,2,1,8,7,0,6,3,4],
    [4,2,1,8,7,0,6,3,5]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
