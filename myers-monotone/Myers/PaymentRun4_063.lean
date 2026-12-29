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

-- Estimated work 37
theorem pay4_0378 : Group ([[2,4,0,5,1,3]] : List (List ℕ)) (Word.level 4 2 (Word.maxSize 4 3) 8 (Word.listed [[2,4,0,5,1,3],
    [3,5,1,0,6,2,4],
    [3,5,1,6,0,2,4],
    [3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 144
theorem pay4_0379 : Group ([[2,4,0,5,1,3]] : List (List ℕ)) (run 4 8 3 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 100
theorem pay4_0380 : Group ([[3,5,1,0,6,2,4]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[4,6,1,0,7,2,5,3],
    [3,6,1,0,7,2,5,4],
    [4,6,1,0,7,8,2,5,3],
    [3,6,1,0,7,8,2,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 154
theorem pay4_0381 : Group ([[4,6,1,0,7,2,5,3]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 335
theorem pay4_0382 : Group ([[3,6,1,0,7,2,5,4],
    [4,6,1,0,7,8,2,5,3],
    [3,6,1,0,7,8,2,5,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 140
theorem pay4_0383 : Group ([[3,5,1,6,0,2,4]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[4,6,1,7,0,2,5,3],
    [3,6,1,7,0,2,5,4],
    [3,5,1,6,7,0,2,4],
    [4,6,1,7,8,0,2,5,3],
    [3,6,1,7,8,0,2,5,4],
    [3,6,1,7,8,0,2,4,5],
    [3,5,1,6,0,7,2,4],
    [4,6,1,7,0,8,2,5,3],
    [3,6,1,7,0,8,2,5,4],
    [3,6,1,7,0,8,2,4,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
