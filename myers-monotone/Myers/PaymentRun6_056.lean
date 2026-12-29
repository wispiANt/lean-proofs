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

-- Estimated work 244
theorem pay6_0336 : Group ([[5,3,2,1,10,0,9,8,7,6,4]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[6,4,3,2,11,1,0,10,9,8,7,5],
    [7,5,3,2,12,1,0,11,10,9,8,4,6],
    [7,4,3,2,12,1,0,11,10,9,8,5,6],
    [6,4,3,2,12,1,0,11,10,9,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 374
theorem pay6_0337 : Group ([[6,4,3,2,11,1,0,10,9,8,7,5],
    [7,5,3,2,12,1,0,11,10,9,8,4,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 301
theorem pay6_0338 : Group ([[7,4,3,2,12,1,0,11,10,9,8,5,6],
    [6,4,3,2,12,1,0,11,10,9,8,5,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay6_0339 : Group ([[4,3,2,1,10,0,9,8,7,6,5]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[5,4,3,2,11,1,0,10,9,8,7,6],
    [6,5,3,2,12,1,0,11,10,9,8,4,7],
    [6,4,3,2,12,1,0,11,10,9,8,7,5],
    [5,4,3,2,12,1,0,11,10,9,8,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 336
theorem pay6_0340 : Group ([[5,4,3,2,11,1,0,10,9,8,7,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 129
theorem pay6_0341 : Group ([[6,5,3,2,12,1,0,11,10,9,8,4,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
