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

-- Estimated work 201
theorem pay6_0360 : Group ([[4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 37
theorem pay6_0361 : Group ([[2,4,0,5,1,3]] : List (List ℕ)) (Word.level 6 2 (Word.maxSize 6 3) 8 (Word.listed [[2,4,0,5,1,3],
    [3,5,1,0,6,2,4],
    [3,5,1,6,0,2,4],
    [3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 187
theorem pay6_0362 : Group ([[2,4,0,5,1,3],
    [3,5,1,0,6,2,4]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 118
theorem pay6_0363 : Group ([[3,5,1,6,0,2,4]] : List (List ℕ)) (Word.level 6 3 (Word.maxSize 6 4) 8 (Word.listed [[4,6,1,7,8,0,2,5,3],
    [3,6,1,7,8,0,2,5,4],
    [4,6,1,7,0,8,2,5,3],
    [3,6,1,7,0,8,2,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 269
theorem pay6_0364 : Group ([[4,6,1,7,8,0,2,5,3],
    [3,6,1,7,8,0,2,5,4]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 216
theorem pay6_0365 : Group ([[4,6,1,7,0,8,2,5,3],
    [3,6,1,7,0,8,2,5,4]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
