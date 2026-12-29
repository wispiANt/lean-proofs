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

-- Estimated work 334
theorem pay4_0042 : Group ([[5,3,2,1,0,10,9,8,4,7,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 50
theorem pay4_0043 : Group ([[6,4,2,1,0,9,8,7,3,5]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 257
theorem pay4_0044 : Group ([[5,3,2,1,8,0,7,6,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,4,2,1,9,0,8,7,5,3],
    [7,4,2,1,10,0,9,8,6,3,5],
    [7,4,2,1,10,0,9,8,5,3,6],
    [6,4,2,1,10,0,9,8,5,3,7],
    [6,3,2,1,9,0,8,7,5,4],
    [6,3,2,1,9,0,8,7,4,5],
    [5,3,2,1,9,0,8,7,4,6],
    [6,3,2,1,10,0,9,8,5,7,4],
    [6,3,2,1,10,0,9,8,4,7,5],
    [5,3,2,1,10,0,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 301
theorem pay4_0045 : Group ([[6,4,2,1,9,0,8,7,5,3],
    [7,4,2,1,10,0,9,8,6,3,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 330
theorem pay4_0046 : Group ([[7,4,2,1,10,0,9,8,5,3,6],
    [6,4,2,1,10,0,9,8,5,3,7]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0047 : Word.endCheck 4 8 5 (Word.listed [[8,4,3,2,11,1,0,10,9,7,6,5],
    [8,4,3,2,11,1,0,10,9,7,5,6]]) [6,3,2,1,9,0,8,7,5,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
