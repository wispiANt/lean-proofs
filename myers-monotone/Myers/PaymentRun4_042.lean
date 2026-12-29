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

-- Estimated work 135
theorem pay4_0252 : Group ([[4,3,1,0,8,7,6,2,5]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,3,1,0,9,8,7,2,6,4],
    [4,3,1,0,9,8,7,2,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 227
theorem pay4_0253 : Group ([[5,3,1,0,9,8,7,2,6,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 233
theorem pay4_0254 : Group ([[4,3,1,0,9,8,7,2,6,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 245
theorem pay4_0255 : Group ([[4,2,1,0,8,7,6,5,3]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,3,2,1,9,8,0,7,6,4],
    [6,4,3,1,10,9,0,8,7,2,5],
    [6,4,2,1,10,9,0,8,7,3,5],
    [6,3,2,1,10,9,0,8,7,4,5],
    [5,3,2,1,10,9,0,8,7,4,6],
    [5,3,2,1,10,9,0,8,6,7,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0256 : Word.endCheck 4 8 5 (terminal 4) [5,3,2,1,9,8,0,7,6,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 413
theorem pay4_0257 : ((Word.positions 5 [5,3,2,1,9,8,0,7,6,4]).take 7).all (Word.firstInsertion 4 8 5 (terminal 4) [5,3,2,1,9,8,0,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

end Myers.Payment
