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

-- Estimated work 209
theorem pay7_0006 : Group ([[2,1,0,5,4,3],
    [3,2,1,0,6,5,4]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 66
theorem pay7_0007 : Group ([[4,2,1,0,7,6,5,3]] : List (List ℕ)) (Word.level 7 3 (Word.maxSize 7 4) 3 (Word.listed [[4,2,1,0,7,6,5,3],
    [5,3,2,1,0,8,7,6,4],
    [5,3,2,1,8,0,7,6,4],
    [5,3,1,0,8,7,6,2,4],
    [5,2,1,0,8,7,6,3,4],
    [4,2,1,0,8,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 415
theorem pay7_0008 : Group ([[4,2,1,0,7,6,5,3],
    [5,3,2,1,0,8,7,6,4]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 232
theorem pay7_0009 : Group ([[5,3,2,1,8,0,7,6,4],
    [5,3,1,0,8,7,6,2,4]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 231
theorem pay7_0010 : Group ([[5,2,1,0,8,7,6,3,4],
    [4,2,1,0,8,7,6,3,5]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 66
theorem pay7_0011 : Group ([[3,2,1,0,7,6,5,4]] : List (List ℕ)) (Word.level 7 3 (Word.maxSize 7 4) 3 (Word.listed [[3,2,1,0,7,6,5,4],
    [4,3,2,1,0,8,7,6,5],
    [5,3,2,1,0,9,8,7,6,4],
    [4,3,2,1,0,9,8,7,6,5],
    [4,3,2,1,8,0,7,6,5],
    [5,3,2,1,9,0,8,7,6,4],
    [4,3,2,1,9,0,8,7,6,5],
    [4,3,1,0,8,7,6,2,5],
    [4,2,1,0,8,7,6,5,3],
    [3,2,1,0,8,7,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
