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

-- Estimated work 320
theorem pay4_0216 : Group ([[6,4,3,2,12,1,0,11,10,8,5,9,7],
    [6,4,3,2,11,1,10,0,9,8,5,7],
    [7,5,4,2,12,1,11,0,10,9,6,3,8],
    [7,5,3,2,12,1,11,0,10,9,6,4,8],
    [7,4,3,2,12,1,11,0,10,9,6,8,5],
    [7,4,3,2,12,1,11,0,10,9,5,8,6],
    [6,4,3,2,12,1,11,0,10,9,5,8,7],
    [6,4,3,2,12,1,11,0,10,8,5,9,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 280
theorem pay4_0217 : Group ([[6,4,3,2,11,1,10,9,0,8,5,7],
    [7,5,4,2,12,1,11,10,0,9,6,3,8],
    [7,5,3,2,12,1,11,10,0,9,6,4,8],
    [7,4,3,2,12,1,11,10,0,9,6,8,5],
    [7,4,3,2,12,1,11,10,0,9,5,8,6],
    [6,4,3,2,12,1,11,10,0,9,5,8,7],
    [6,4,3,2,12,1,11,10,0,8,5,9,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 320
theorem pay4_0218 : Group ([[6,4,3,1,11,0,10,9,8,5,2,7],
    [6,4,2,1,11,0,10,9,8,5,3,7],
    [6,3,2,1,11,0,10,9,8,5,4,7],
    [6,3,2,1,11,0,10,9,8,5,7,4],
    [6,3,2,1,11,0,10,9,8,4,7,5],
    [5,3,2,1,11,0,10,9,8,4,7,6],
    [5,3,2,1,11,0,10,9,7,4,8,6],
    [5,3,2,1,11,0,10,8,7,4,9,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 399
theorem pay4_0219 : Group ([[5,3,2,1,10,0,9,8,6,7,4]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[6,3,2,1,11,0,10,9,7,8,4,5],
    [5,3,2,1,11,0,10,9,7,8,4,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay4_0220 : Group ([[6,3,2,1,11,0,10,9,7,8,4,5],
    [5,3,2,1,11,0,10,9,7,8,4,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 60
theorem pay4_0221 : Group ([[4,3,2,1,9,0,8,7,6,5]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[4,3,2,1,9,0,8,7,6,5],
    [5,4,3,1,10,0,9,8,7,2,6],
    [5,4,2,1,10,0,9,8,7,3,6],
    [5,3,2,1,10,0,9,8,7,6,4],
    [4,3,2,1,10,0,9,8,7,6,5],
    [4,3,2,1,10,0,9,8,6,7,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
