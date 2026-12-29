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

-- Estimated work 100
theorem pay7_0000 : Group ([[1,0,3,2],
    [1,3,0,2],
    [1,0,4,3,2]] : List (List ℕ)) (run 7 3 2 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 89
theorem pay7_0001 : Group ([[1,3,0,4,2]] : List (List ℕ)) (Word.level 7 2 (Word.maxSize 7 3) 3 (Word.listed [[3,5,1,0,6,4,2],
    [2,5,1,0,6,4,3],
    [3,5,1,6,0,4,2],
    [2,5,1,6,0,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 238
theorem pay7_0002 : Group ([[3,5,1,0,6,4,2],
    [2,5,1,0,6,4,3]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 213
theorem pay7_0003 : Group ([[3,5,1,6,0,4,2],
    [2,5,1,6,0,4,3]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 352
theorem pay7_0004 : Group ([[1,3,4,0,2],
    [1,4,0,3,2],
    [2,0,4,1,3],
    [2,0,4,3,1],
    [2,1,0,4,3],
    [2,1,4,0,3]] : List (List ℕ)) (run 7 3 2 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 47
theorem pay7_0005 : Group ([[2,1,0,5,4,3]] : List (List ℕ)) (Word.level 7 2 (Word.maxSize 7 3) 3 (Word.listed [[2,1,0,5,4,3],
    [3,2,1,0,6,5,4],
    [4,2,1,0,7,6,5,3],
    [3,2,1,0,7,6,5,4],
    [3,2,1,6,0,5,4],
    [4,2,1,7,0,6,5,3],
    [3,2,1,7,0,6,5,4],
    [3,2,0,6,5,1,4],
    [3,1,0,6,5,4,2],
    [2,1,0,6,5,4,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
