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

-- Estimated work 346
theorem pay7_0150 : Group ([[3,2,0,6,5,1,4],
    [3,1,0,6,5,4,2],
    [2,1,0,6,5,4,3]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 37
theorem pay7_0151 : Group ([[2,1,5,0,4,3]] : List (List ℕ)) (Word.level 7 2 (Word.maxSize 7 3) 3 (Word.listed [[2,1,5,0,4,3],
    [3,2,6,0,5,1,4],
    [3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3],
    [2,1,5,0,6,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 221
theorem pay7_0152 : Group ([[2,1,5,0,4,3],
    [3,2,6,0,5,1,4]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 353
theorem pay7_0153 : Group ([[3,1,6,0,5,4,2],
    [2,1,6,0,5,4,3],
    [2,1,5,6,0,4,3]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 133
theorem pay7_0154 : Group ([[2,1,5,0,6,4,3]] : List (List ℕ)) (Word.level 7 3 (Word.maxSize 7 4) 3 (Word.listed [[4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4],
    [4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 282
theorem pay7_0155 : Group ([[4,2,7,1,0,8,6,5,3],
    [3,2,7,1,0,8,6,5,4]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
