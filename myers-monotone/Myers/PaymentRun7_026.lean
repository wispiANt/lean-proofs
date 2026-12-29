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

-- Estimated work 165
theorem pay7_0156 : Group ([[4,2,7,1,8,0,6,5,3],
    [3,2,7,1,8,0,6,5,4]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 37
theorem pay7_0157 : Group ([[2,4,0,5,1,3]] : List (List ℕ)) (Word.level 7 2 (Word.maxSize 7 3) 3 (Word.listed [[2,4,0,5,1,3],
    [3,5,1,0,6,2,4],
    [3,5,1,6,0,2,4],
    [3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 163
theorem pay7_0158 : Group ([[2,4,0,5,1,3],
    [3,5,1,0,6,2,4]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 111
theorem pay7_0159 : Group ([[3,5,1,6,0,2,4]] : List (List ℕ)) (Word.level 7 3 (Word.maxSize 7 4) 3 (Word.listed [[4,6,1,7,8,0,2,5,3],
    [3,6,1,7,8,0,2,5,4],
    [4,6,1,7,0,8,2,5,3],
    [3,6,1,7,0,8,2,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 390
theorem pay7_0160 : Group ([[4,6,1,7,8,0,2,5,3],
    [3,6,1,7,8,0,2,5,4],
    [4,6,1,7,0,8,2,5,3],
    [3,6,1,7,0,8,2,5,4]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 328
theorem pay7_0161 : Group ([[3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
