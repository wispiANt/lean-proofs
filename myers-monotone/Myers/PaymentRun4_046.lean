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

-- Estimated work 49
theorem pay4_0276 : Group ([[4,2,1,7,0,6,5,3]] : List (List ℕ)) (Word.level 4 3 (Word.maxSize 4 4) 8 (Word.listed [[4,2,1,7,0,6,5,3],
    [5,3,2,8,0,7,6,1,4],
    [5,3,1,8,0,7,6,2,4],
    [5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5],
    [4,2,1,8,0,7,5,6,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 340
theorem pay4_0277 : Group ([[4,2,1,7,0,6,5,3]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,3,2,9,1,0,8,7,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0278 : Word.endCheck 4 8 5 (terminal 4) [6,3,2,9,1,0,8,7,5,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 411
theorem pay4_0279 : ((Word.positions 5 [6,3,2,9,1,0,8,7,5,4]).take 6).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,9,1,0,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 259
theorem pay4_0280 : ((Word.positions 5 [6,3,2,9,1,0,8,7,5,4]).drop 6).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,9,1,0,8,7,5,4]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 219
theorem pay4_0281 : Group ([[5,3,2,8,0,7,6,1,4],
    [5,3,1,8,0,7,6,2,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
