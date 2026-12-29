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

-- Estimated work 155
theorem pay6_0282 : ((Word.positions 7 [8,5,4,3,2,13,1,0,12,11,10,9,6,7]).drop 12).all (Word.firstInsertion 6 8 7 (terminal 6) [8,5,4,3,2,13,1,0,12,11,10,9,6,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 298
theorem pay6_0283 : Group ([[6,4,3,2,1,12,0,11,10,9,8,5,7]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[7,5,4,3,2,13,1,0,12,11,10,9,6,8],
    [8,5,4,3,2,14,1,0,13,12,11,10,7,9,6],
    [8,5,4,3,2,14,1,0,13,12,11,10,6,9,7],
    [7,5,4,3,2,14,1,0,13,12,11,10,6,9,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 328
theorem pay6_0284 : Group ([[7,5,4,3,2,13,1,0,12,11,10,9,6,8],
    [8,5,4,3,2,14,1,0,13,12,11,10,7,9,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 317
theorem pay6_0285 : Group ([[8,5,4,3,2,14,1,0,13,12,11,10,6,9,7],
    [7,5,4,3,2,14,1,0,13,12,11,10,6,9,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 145
theorem pay6_0286 : Group ([[6,4,3,2,1,12,0,11,10,9,7,8,5]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 56
theorem pay6_0287 : Group ([[5,4,3,2,1,11,0,10,9,8,7,6]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[5,4,3,2,1,11,0,10,9,8,7,6],
    [6,5,4,2,1,12,0,11,10,9,8,3,7],
    [6,5,3,2,1,12,0,11,10,9,8,4,7],
    [6,4,3,2,1,12,0,11,10,9,8,7,5],
    [5,4,3,2,1,12,0,11,10,9,8,7,6],
    [5,4,3,2,1,12,0,11,10,9,7,8,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
