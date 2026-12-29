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

-- Estimated work 151
theorem pay6_0330 : Group ([[6,4,2,1,10,0,9,8,7,3,5]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 226
theorem pay6_0331 : Group ([[6,3,2,1,10,0,9,8,7,4,5]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 263
theorem pay6_0332 : Group ([[5,3,2,1,10,0,9,8,7,4,6]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 52
theorem pay6_0333 : Group ([[4,3,2,1,9,0,8,7,6,5]] : List (List ℕ)) (Word.level 6 4 (Word.maxSize 6 5) 8 (Word.listed [[4,3,2,1,9,0,8,7,6,5],
    [5,4,2,1,10,0,9,8,7,3,6],
    [5,3,2,1,10,0,9,8,7,6,4],
    [4,3,2,1,10,0,9,8,7,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 310
theorem pay6_0334 : Group ([[4,3,2,1,9,0,8,7,6,5]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 171
theorem pay6_0335 : Group ([[5,4,2,1,10,0,9,8,7,3,6]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
