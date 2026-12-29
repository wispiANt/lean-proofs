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

-- Estimated work 320
theorem pay5_0264 : Group ([[7,5,4,3,2,14,1,0,13,12,11,6,10,9,8],
    [7,5,4,3,2,14,1,0,13,12,11,6,9,10,8],
    [7,5,4,3,2,13,1,12,0,11,10,6,9,8],
    [8,6,5,3,2,14,1,13,0,12,11,7,10,4,9],
    [8,6,4,3,2,14,1,13,0,12,11,7,10,5,9],
    [8,6,4,3,2,14,1,13,0,12,11,7,10,9,5],
    [8,5,4,3,2,14,1,13,0,12,11,7,10,9,6],
    [8,5,4,3,2,14,1,13,0,12,11,6,10,9,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 320
theorem pay5_0265 : Group ([[7,5,4,3,2,14,1,13,0,12,11,6,10,9,8],
    [7,5,4,3,2,13,1,12,11,0,10,6,9,8],
    [8,6,4,3,2,14,1,13,12,0,11,7,10,5,9],
    [8,6,4,3,2,14,1,13,12,0,11,7,10,9,5],
    [8,5,4,3,2,14,1,13,12,0,11,7,10,9,6],
    [8,5,4,3,2,14,1,13,12,0,11,6,10,9,7],
    [7,5,4,3,2,14,1,13,12,0,11,6,10,9,8],
    [7,5,4,3,1,13,0,12,11,10,6,9,2,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 320
theorem pay5_0266 : Group ([[7,5,4,2,1,13,0,12,11,10,6,9,3,8],
    [7,5,3,2,1,13,0,12,11,10,6,9,4,8],
    [7,5,3,2,1,13,0,12,11,10,6,9,8,4],
    [7,4,3,2,1,13,0,12,11,10,6,9,8,5],
    [7,4,3,2,1,13,0,12,11,10,5,9,8,6],
    [6,4,3,2,1,13,0,12,11,10,5,9,8,7],
    [6,4,3,2,1,13,0,12,11,10,5,8,9,7],
    [6,4,3,2,1,13,0,12,11,9,5,8,10,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 170
theorem pay5_0267 : Group ([[6,4,3,2,1,11,0,10,9,7,5,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 257
theorem pay5_0268 : Group ([[7,5,3,2,1,12,0,11,10,8,6,9,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 268
theorem pay5_0269 : Group ([[7,4,3,2,1,12,0,11,10,8,6,9,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
