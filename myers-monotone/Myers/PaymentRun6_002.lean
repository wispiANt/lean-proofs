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

-- Estimated work 84
theorem pay6_0012 : Group ([[3,2,1,0,7,6,5,4]] : List (List ℕ)) (Word.level 6 3 (Word.maxSize 6 4) 8 (Word.listed [[3,2,1,0,7,6,5,4],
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

-- Estimated work 316
theorem pay6_0013 : Group ([[3,2,1,0,7,6,5,4],
    [4,3,2,1,0,8,7,6,5]] : List (List ℕ)) (run 6 8 4 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 68
theorem pay6_0014 : Group ([[5,3,2,1,0,9,8,7,6,4]] : List (List ℕ)) (Word.level 6 4 (Word.maxSize 6 5) 8 (Word.listed [[5,3,2,1,0,9,8,7,6,4],
    [6,4,3,2,1,0,10,9,8,7,5],
    [6,4,3,2,1,10,0,9,8,7,5],
    [6,4,2,1,0,10,9,8,7,3,5],
    [6,3,2,1,0,10,9,8,7,4,5],
    [5,3,2,1,0,10,9,8,7,4,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 313
theorem pay6_0015 : Group ([[5,3,2,1,0,9,8,7,6,4]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 287
theorem pay6_0016 : Group ([[6,4,3,2,1,0,10,9,8,7,5]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[8,5,4,3,2,1,0,12,11,10,9,7,6],
    [8,5,4,3,2,1,12,0,11,10,9,7,6],
    [7,4,3,2,1,0,11,10,9,8,6,5],
    [7,4,3,2,1,0,11,10,9,8,5,6],
    [6,4,3,2,1,0,11,10,9,8,5,7],
    [7,4,3,2,1,0,12,11,10,9,6,8,5],
    [7,4,3,2,1,0,12,11,10,9,5,8,6],
    [6,4,3,2,1,0,12,11,10,9,5,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 232
theorem pay6_0017 : Group ([[8,5,4,3,2,1,0,12,11,10,9,7,6],
    [8,5,4,3,2,1,12,0,11,10,9,7,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
