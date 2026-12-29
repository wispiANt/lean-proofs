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

-- Estimated work 291
theorem pay5_0990 : Group ([[4,3,2,10,1,0,9,8,7,6,5],
    [4,3,2,10,1,0,9,8,6,7,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 279
theorem pay5_0991 : Group ([[4,3,2,9,1,8,0,7,6,5],
    [5,4,2,10,1,9,0,8,7,3,6],
    [5,3,2,10,1,9,0,8,7,6,4],
    [4,3,2,10,1,9,0,8,7,6,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 91
theorem pay5_0992 : Group ([[3,2,1,8,0,7,5,6,4]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 356
theorem pay5_0993 : Group ([[3,2,0,6,5,1,4]] : List (List ℕ)) (run 5 14 3 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 195
theorem pay5_0994 : Group ([[3,1,0,6,5,4,2]] : List (List ℕ)) (Word.level 5 3 (Word.maxSize 5 4) 14 (Word.listed [[4,2,1,7,6,0,5,3],
    [5,3,1,8,7,0,6,2,4],
    [5,2,1,8,7,0,6,3,4],
    [4,2,1,8,7,0,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 356
theorem pay5_0995 : Group ([[4,2,1,7,6,0,5,3],
    [5,3,1,8,7,0,6,2,4],
    [5,2,1,8,7,0,6,3,4],
    [4,2,1,8,7,0,6,3,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
