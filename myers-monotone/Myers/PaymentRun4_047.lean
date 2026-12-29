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

-- Estimated work 207
theorem pay4_0282 : Group ([[5,2,1,8,0,7,6,3,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,3,2,9,1,0,8,7,4,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0283 : Word.endCheck 4 8 5 (terminal 4) [6,3,2,9,1,0,8,7,4,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 397
theorem pay4_0284 : ((Word.positions 5 [6,3,2,9,1,0,8,7,4,5]).take 9).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,9,1,0,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 239
theorem pay4_0285 : ((Word.positions 5 [6,3,2,9,1,0,8,7,4,5]).drop 9).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,9,1,0,8,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 252
theorem pay4_0286 : Group ([[4,2,1,8,0,7,6,3,5]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,3,2,9,1,0,8,7,4,6],
    [6,3,2,10,1,0,9,8,5,7,4],
    [6,3,2,10,1,0,9,8,4,7,5],
    [5,3,2,10,1,0,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 329
theorem pay4_0287 : Group ([[5,3,2,9,1,0,8,7,4,6],
    [6,3,2,10,1,0,9,8,5,7,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
