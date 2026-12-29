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

-- Estimated work 263
theorem pay4_0366 : Group ([[4,3,9,2,1,0,10,8,7,6,5]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[5,4,10,3,2,1,0,11,9,8,7,6],
    [6,5,11,3,2,1,0,12,10,9,8,7,4],
    [6,4,11,3,2,1,0,12,10,9,8,7,5],
    [5,4,11,3,2,1,0,12,10,9,8,7,6],
    [5,4,11,3,2,1,0,12,10,9,8,6,7],
    [5,4,10,3,2,1,11,0,9,8,7,6],
    [6,5,11,3,2,1,12,0,10,9,8,7,4],
    [6,4,11,3,2,1,12,0,10,9,8,7,5],
    [5,4,11,3,2,1,12,0,10,9,8,7,6],
    [5,4,11,3,2,1,12,0,10,9,8,6,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 400
theorem pay4_0367 : Group ([[5,4,10,3,2,1,0,11,9,8,7,6],
    [6,5,11,3,2,1,0,12,10,9,8,7,4],
    [6,4,11,3,2,1,0,12,10,9,8,7,5],
    [5,4,11,3,2,1,0,12,10,9,8,7,6],
    [5,4,11,3,2,1,0,12,10,9,8,6,7],
    [5,4,10,3,2,1,11,0,9,8,7,6],
    [6,5,11,3,2,1,12,0,10,9,8,7,4],
    [6,4,11,3,2,1,12,0,10,9,8,7,5],
    [5,4,11,3,2,1,12,0,10,9,8,7,6],
    [5,4,11,3,2,1,12,0,10,9,8,6,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 219
theorem pay4_0368 : Group ([[4,3,9,2,1,0,10,8,7,5,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 263
theorem pay4_0369 : Group ([[4,3,8,2,1,9,0,7,6,5],
    [5,4,9,2,1,10,0,8,7,6,3]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 287
theorem pay4_0370 : Group ([[5,3,9,2,1,10,0,8,7,6,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 348
theorem pay4_0371 : Group ([[4,3,9,2,1,10,0,8,7,6,5],
    [4,3,9,2,1,10,0,8,7,5,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
