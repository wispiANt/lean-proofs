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

-- Estimated work 241
theorem pay6_0342 : Group ([[6,4,3,2,12,1,0,11,10,9,8,7,5]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 238
theorem pay6_0343 : Group ([[5,4,3,2,12,1,0,11,10,9,8,7,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 284
theorem pay6_0344 : Group ([[4,3,1,0,8,7,6,2,5],
    [4,2,1,0,8,7,6,5,3]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 188
theorem pay6_0345 : Group ([[3,2,1,0,8,7,6,5,4]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 51
theorem pay6_0346 : Group ([[3,2,1,6,0,5,4]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 49
theorem pay6_0347 : Group ([[4,2,1,7,0,6,5,3]] : List (List ℕ)) (Word.level 6 3 (Word.maxSize 6 4) 8 (Word.listed [[4,2,1,7,0,6,5,3],
    [5,3,1,8,0,7,6,2,4],
    [5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
