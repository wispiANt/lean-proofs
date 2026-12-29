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

-- Estimated work 180
theorem pay4_0258 : ((Word.positions 5 [5,3,2,1,9,8,0,7,6,4]).drop 7).all (Word.firstInsertion 4 8 5 (terminal 4) [5,3,2,1,9,8,0,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 396
theorem pay4_0259 : Group ([[6,4,3,1,10,9,0,8,7,2,5],
    [6,4,2,1,10,9,0,8,7,3,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 365
theorem pay4_0260 : Group ([[6,3,2,1,10,9,0,8,7,4,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 392
theorem pay4_0261 : Group ([[5,3,2,1,10,9,0,8,7,4,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 144
theorem pay4_0262 : Group ([[5,3,2,1,10,9,0,8,6,7,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 241
theorem pay4_0263 : Group ([[3,2,1,0,8,7,6,5,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[4,3,2,1,9,8,0,7,6,5],
    [5,4,3,1,10,9,0,8,7,2,6],
    [5,4,2,1,10,9,0,8,7,3,6],
    [5,3,2,1,10,9,0,8,7,6,4],
    [4,3,2,1,10,9,0,8,7,6,5],
    [4,3,2,1,10,9,0,8,6,7,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
