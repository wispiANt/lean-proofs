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

-- Estimated work 338
theorem pay6_0366 : Group ([[3,5,0,6,1,4,2],
    [2,5,0,6,1,4,3],
    [2,4,0,6,1,5,3]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 47
theorem pay6_0367 : Group ([[2,4,5,0,1,3]] : List (List ℕ)) (Word.level 6 2 (Word.maxSize 6 3) 8 (Word.listed [[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3],
    [2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 315
theorem pay6_0368 : Group ([[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 266
theorem pay6_0369 : Group ([[2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]] : List (List ℕ)) (run 6 8 3 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
