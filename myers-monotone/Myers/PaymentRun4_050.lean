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

-- Estimated work 404
theorem pay4_0300 : ((Word.positions 5 [5,3,2,9,1,0,8,7,6,4]).take 4).all (Word.firstInsertion 4 8 5 (Word.listed [[7,4,3,11,2,1,0,10,9,8,6,5]]) [5,3,2,9,1,0,8,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 268
theorem pay4_0301 : ((Word.positions 5 [5,3,2,9,1,0,8,7,6,4]).drop 4).all (Word.firstInsertion 4 8 5 (Word.listed [[7,4,3,11,2,1,0,10,9,8,6,5]]) [5,3,2,9,1,0,8,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 40
theorem pay4_0302 : Group ([[7,4,3,11,2,1,0,10,9,8,6,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 167
theorem pay4_0303 : Group ([[6,4,3,10,1,0,9,8,7,2,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 337
theorem pay4_0304 : Group ([[6,4,2,10,1,0,9,8,7,3,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 391
theorem pay4_0305 : Group ([[6,3,2,10,1,0,9,8,7,4,5]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[7,4,3,11,2,1,0,10,9,8,5,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
