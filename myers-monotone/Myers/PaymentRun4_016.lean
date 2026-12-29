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

-- Estimated work 360
theorem pay4_0096 : Group ([[7,5,4,3,2,1,11,0,10,9,8,6],
    [8,6,5,3,2,1,12,0,11,10,9,7,4],
    [9,6,5,3,2,1,13,0,12,11,10,8,4,7],
    [8,6,4,3,2,1,12,0,11,10,9,7,5],
    [8,5,4,3,2,1,12,0,11,10,9,7,6],
    [8,5,4,3,2,1,12,0,11,10,9,6,7],
    [7,5,4,3,2,1,12,0,11,10,9,6,8],
    [8,5,4,3,2,1,13,0,12,11,10,7,9,6],
    [7,5,4,2,1,0,11,10,9,8,6,3]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 360
theorem pay4_0097 : Group ([[8,6,4,2,1,0,12,11,10,9,7,3,5],
    [8,5,4,2,1,0,12,11,10,9,7,3,6],
    [8,5,4,2,1,0,12,11,10,9,6,3,7],
    [7,5,4,2,1,0,12,11,10,9,6,3,8],
    [7,5,3,2,1,0,11,10,9,8,6,4],
    [8,5,3,2,1,0,12,11,10,9,7,4,6],
    [8,5,3,2,1,0,12,11,10,9,6,4,7],
    [7,5,3,2,1,0,12,11,10,9,6,4,8],
    [7,4,3,2,1,0,11,10,9,8,6,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 400
theorem pay4_0098 : Group ([[7,4,3,2,1,0,11,10,9,8,5,6],
    [6,4,3,2,1,0,11,10,9,8,5,7],
    [7,4,3,2,1,0,12,11,10,9,6,8,5],
    [7,4,3,2,1,0,12,11,10,9,5,8,6],
    [6,4,3,2,1,0,12,11,10,9,5,8,7],
    [6,4,3,2,1,0,11,10,9,7,5,8],
    [7,5,3,2,1,0,12,11,10,8,6,9,4],
    [7,4,3,2,1,0,12,11,10,8,6,9,5],
    [7,4,3,2,1,0,12,11,10,8,5,9,6],
    [6,4,3,2,1,0,12,11,10,8,5,9,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 119
theorem pay4_0099 : Group ([[7,5,4,2,1,0,11,10,9,8,3,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 108
theorem pay4_0100 : Group ([[7,5,3,2,1,0,11,10,9,8,4,6]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[7,5,3,2,1,0,11,10,9,8,4,6],
    [8,6,4,3,2,1,0,12,11,10,9,5,7],
    [8,6,4,3,2,1,12,0,11,10,9,5,7],
    [8,6,4,2,1,0,12,11,10,9,5,3,7],
    [8,6,3,2,1,0,12,11,10,9,5,4,7],
    [8,6,3,2,1,0,12,11,10,9,4,5,7],
    [8,5,3,2,1,0,12,11,10,9,4,7,6],
    [7,5,3,2,1,0,12,11,10,8,4,9,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 320
theorem pay4_0101 : Group ([[7,5,3,2,1,0,11,10,9,8,4,6],
    [8,6,4,3,2,1,0,12,11,10,9,5,7],
    [8,6,4,3,2,1,12,0,11,10,9,5,7],
    [8,6,4,2,1,0,12,11,10,9,5,3,7],
    [8,6,3,2,1,0,12,11,10,9,5,4,7],
    [8,6,3,2,1,0,12,11,10,9,4,5,7],
    [8,5,3,2,1,0,12,11,10,9,4,7,6],
    [7,5,3,2,1,0,12,11,10,8,4,9,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

end Myers.Payment
