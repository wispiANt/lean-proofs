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

-- Estimated work 272
theorem pay7_0012 : Group ([[3,2,1,0,7,6,5,4],
    [4,3,2,1,0,8,7,6,5]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 68
theorem pay7_0013 : Group ([[5,3,2,1,0,9,8,7,6,4]] : List (List ℕ)) (Word.level 7 4 (Word.maxSize 7 5) 3 (Word.listed [[5,3,2,1,0,9,8,7,6,4],
    [6,4,3,2,1,0,10,9,8,7,5],
    [6,4,3,2,1,10,0,9,8,7,5],
    [6,4,2,1,0,10,9,8,7,3,5],
    [6,3,2,1,0,10,9,8,7,4,5],
    [5,3,2,1,0,10,9,8,7,4,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 252
theorem pay7_0014 : Group ([[5,3,2,1,0,9,8,7,6,4]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 287
theorem pay7_0015 : Group ([[6,4,3,2,1,0,10,9,8,7,5]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 294
theorem pay7_0016 : Group ([[6,4,3,2,1,10,0,9,8,7,5],
    [6,4,2,1,0,10,9,8,7,3,5]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 333
theorem pay7_0017 : Group ([[6,3,2,1,0,10,9,8,7,4,5],
    [5,3,2,1,0,10,9,8,7,4,6]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
