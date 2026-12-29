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

-- Estimated work 55
theorem pay4_0174 : ((Word.positions 5 [4,3,2,1,0,10,9,8,7,6,5]).drop 12).all (Word.firstInsertion 4 8 5 (Word.listed [[4,3,2,1,0,10,9,8,7,6,5],
    [5,4,3,2,1,11,10,0,9,8,7,6],
    [6,5,4,2,1,12,11,0,10,9,8,3,7],
    [6,5,3,2,1,12,11,0,10,9,8,4,7],
    [6,4,3,2,1,12,11,0,10,9,8,7,5],
    [5,4,3,2,1,12,11,0,10,9,8,7,6],
    [5,4,3,2,1,12,11,0,10,9,7,8,6],
    [5,4,3,2,1,12,11,0,10,8,7,9,6],
    [5,4,3,2,1,11,10,9,0,8,7,6],
    [6,5,4,2,1,12,11,10,0,9,8,3,7],
    [6,5,3,2,1,12,11,10,0,9,8,4,7],
    [6,4,3,2,1,12,11,10,0,9,8,7,5],
    [5,4,3,2,1,12,11,10,0,9,8,7,6],
    [5,4,3,2,1,12,11,10,0,9,7,8,6],
    [5,4,3,2,1,12,11,10,0,8,7,9,6],
    [5,4,3,2,0,11,10,9,8,1,7,6],
    [5,4,3,1,0,11,10,9,8,7,2,6],
    [5,4,2,1,0,11,10,9,8,7,3,6],
    [5,3,2,1,0,11,10,9,8,7,6,4],
    [4,3,2,1,0,11,10,9,8,7,6,5],
    [4,3,2,1,0,11,10,9,8,7,5,6],
    [4,3,2,1,0,11,10,9,8,6,7,5],
    [4,3,2,1,0,11,10,9,7,6,8,5]]) [4,3,2,1,0,10,9,8,7,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay4_0175 : Group ([[4,3,2,1,0,10,9,8,7,6,5],
    [5,4,3,2,1,11,10,0,9,8,7,6],
    [6,5,4,2,1,12,11,0,10,9,8,3,7],
    [6,5,3,2,1,12,11,0,10,9,8,4,7],
    [6,4,3,2,1,12,11,0,10,9,8,7,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0176 : Group ([[5,4,3,2,1,12,11,0,10,9,8,7,6],
    [5,4,3,2,1,12,11,0,10,9,7,8,6],
    [5,4,3,2,1,12,11,0,10,8,7,9,6],
    [5,4,3,2,1,11,10,9,0,8,7,6],
    [6,5,4,2,1,12,11,10,0,9,8,3,7],
    [6,5,3,2,1,12,11,10,0,9,8,4,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0177 : Group ([[6,4,3,2,1,12,11,10,0,9,8,7,5],
    [5,4,3,2,1,12,11,10,0,9,8,7,6],
    [5,4,3,2,1,12,11,10,0,9,7,8,6],
    [5,4,3,2,1,12,11,10,0,8,7,9,6],
    [5,4,3,2,0,11,10,9,8,1,7,6],
    [5,4,3,1,0,11,10,9,8,7,2,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0178 : Group ([[5,4,2,1,0,11,10,9,8,7,3,6],
    [5,3,2,1,0,11,10,9,8,7,6,4],
    [4,3,2,1,0,11,10,9,8,7,6,5],
    [4,3,2,1,0,11,10,9,8,7,5,6],
    [4,3,2,1,0,11,10,9,8,6,7,5],
    [4,3,2,1,0,11,10,9,7,6,8,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 326
theorem pay4_0179 : Group ([[4,3,2,1,0,10,9,8,6,7,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
