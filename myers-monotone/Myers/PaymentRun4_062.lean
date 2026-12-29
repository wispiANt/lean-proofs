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

-- Estimated work 286
theorem pay4_0372 : Group ([[3,2,7,1,0,8,6,4,5],
    [3,2,6,1,7,0,5,4],
    [4,3,7,1,8,0,6,5,2]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 88
theorem pay4_0373 : Group ([[4,2,7,1,8,0,6,5,3]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,3,9,2,10,1,0,8,7,4,5],
    [5,3,9,2,10,1,0,8,7,4,6],
    [5,2,8,1,9,0,7,6,3,4],
    [4,2,8,1,9,0,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 185
theorem pay4_0374 : Group ([[6,3,9,2,10,1,0,8,7,4,5],
    [5,3,9,2,10,1,0,8,7,4,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 304
theorem pay4_0375 : Group ([[5,2,8,1,9,0,7,6,3,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 324
theorem pay4_0376 : Group ([[4,2,8,1,9,0,7,6,3,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 390
theorem pay4_0377 : Group ([[3,2,7,1,8,0,6,5,4],
    [3,2,7,1,8,0,6,4,5]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
