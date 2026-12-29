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

-- Estimated work 109
theorem pay4_0294 : Group ([[4,3,2,8,0,7,6,1,5]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 156
theorem pay4_0295 : Group ([[4,3,1,8,0,7,6,2,5]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,3,1,9,0,8,7,2,6,4],
    [4,3,1,9,0,8,7,2,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 219
theorem pay4_0296 : Group ([[5,3,1,9,0,8,7,2,6,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 237
theorem pay4_0297 : Group ([[4,3,1,9,0,8,7,2,6,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 289
theorem pay4_0298 : Group ([[4,2,1,8,0,7,6,5,3]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,3,2,9,1,0,8,7,6,4],
    [6,4,3,10,1,0,9,8,7,2,5],
    [6,4,2,10,1,0,9,8,7,3,5],
    [6,3,2,10,1,0,9,8,7,4,5],
    [5,3,2,10,1,0,9,8,7,4,6],
    [5,3,2,10,1,0,9,8,6,7,4],
    [5,3,2,9,1,8,0,7,6,4],
    [6,4,2,10,1,9,0,8,7,3,5],
    [6,3,2,10,1,9,0,8,7,4,5],
    [5,3,2,10,1,9,0,8,7,4,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0299 : Word.endCheck 4 8 5 (Word.listed [[7,4,3,11,2,1,0,10,9,8,6,5]]) [5,3,2,9,1,0,8,7,6,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
