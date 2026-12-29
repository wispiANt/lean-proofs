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

-- Estimated work 250
theorem pay4_0390 : Group ([[5,7,1,8,0,9,2,6,3,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 256
theorem pay4_0391 : Group ([[4,7,1,8,0,9,2,6,3,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 192
theorem pay4_0392 : Group ([[3,6,1,7,0,8,2,5,4],
    [3,6,1,7,0,8,2,4,5]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 310
theorem pay4_0393 : Group ([[3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3]] : List (List ℕ)) (run 4 8 3 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 241
theorem pay4_0394 : Group ([[2,4,0,6,1,5,3]] : List (List ℕ)) (run 4 8 3 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 47
theorem pay4_0395 : Group ([[2,4,5,0,1,3]] : List (List ℕ)) (Word.level 4 2 (Word.maxSize 4 3) 8 (Word.listed [[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3],
    [2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
