module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentThin

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 364
theorem pay5_0846 : Group ([[5,4,3,2,11,1,10,0,9,8,6,7],
    [6,5,3,2,12,1,11,0,10,9,7,8,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 169
theorem pay5_0847 : Group ([[5,4,3,1,10,0,9,8,7,2,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 279
theorem pay5_0848 : Group ([[5,4,2,1,10,0,9,8,7,3,6]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[6,5,3,2,11,1,0,10,9,8,4,7],
    [7,6,3,2,12,1,0,11,10,9,4,8,5],
    [7,5,3,2,12,1,0,11,10,9,4,8,6],
    [6,5,3,2,12,1,0,11,10,9,4,8,7],
    [7,5,3,2,12,1,11,0,10,9,4,8,6],
    [6,5,3,2,12,1,11,0,10,9,4,8,7],
    [6,5,2,1,11,0,10,9,8,3,7,4],
    [6,4,2,1,11,0,10,9,8,3,7,5],
    [5,4,2,1,11,0,10,9,8,3,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 360
theorem pay5_0849 : Group ([[6,5,3,2,11,1,0,10,9,8,4,7],
    [7,6,3,2,12,1,0,11,10,9,4,8,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 225
theorem pay5_0850 : Group ([[7,5,3,2,12,1,0,11,10,9,4,8,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 255
theorem pay5_0851 : Group ([[6,5,3,2,12,1,0,11,10,9,4,8,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
