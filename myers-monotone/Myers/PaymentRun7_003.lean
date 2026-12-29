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

-- Estimated work 68
theorem pay7_0018 : Group ([[4,3,2,1,0,9,8,7,6,5]] : List (List ℕ)) (Word.level 7 4 (Word.maxSize 7 5) 3 (Word.listed [[4,3,2,1,0,9,8,7,6,5],
    [5,4,3,2,1,0,10,9,8,7,6],
    [6,4,3,2,1,0,11,10,9,8,7,5],
    [5,4,3,2,1,0,11,10,9,8,7,6],
    [5,4,3,2,1,10,0,9,8,7,6],
    [6,4,3,2,1,11,0,10,9,8,7,5],
    [5,4,3,2,1,11,0,10,9,8,7,6],
    [5,4,2,1,0,10,9,8,7,3,6],
    [5,3,2,1,0,10,9,8,7,6,4],
    [4,3,2,1,0,10,9,8,7,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 350
theorem pay7_0019 : Group ([[4,3,2,1,0,9,8,7,6,5],
    [5,4,3,2,1,0,10,9,8,7,6]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 88
theorem pay7_0020 : Group ([[6,4,3,2,1,0,11,10,9,8,7,5]] : List (List ℕ)) (Word.level 7 5 (Word.maxSize 7 6) 3 (Word.listed [[6,4,3,2,1,0,11,10,9,8,7,5],
    [7,5,4,3,2,1,0,12,11,10,9,8,6],
    [7,5,4,3,2,1,12,0,11,10,9,8,6],
    [7,5,3,2,1,0,12,11,10,9,8,4,6],
    [7,4,3,2,1,0,12,11,10,9,8,5,6],
    [6,4,3,2,1,0,12,11,10,9,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 361
theorem pay7_0021 : Group ([[6,4,3,2,1,0,11,10,9,8,7,5]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 308
theorem pay7_0022 : Group ([[7,5,4,3,2,1,0,12,11,10,9,8,6]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 341
theorem pay7_0023 : Group ([[7,5,4,3,2,1,12,0,11,10,9,8,6],
    [7,5,3,2,1,0,12,11,10,9,8,4,6]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
