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

-- Estimated work 240
theorem pay5_0180 : Group ([[8,6,4,3,2,1,14,13,12,0,11,7,10,9,5],
    [8,5,4,3,2,1,14,13,12,0,11,7,10,9,6],
    [8,5,4,3,2,1,14,13,12,0,11,6,10,9,7],
    [7,5,4,3,2,1,14,13,12,0,11,6,10,9,8],
    [7,5,4,3,1,0,13,12,11,10,6,9,2,8],
    [7,5,4,2,1,0,13,12,11,10,6,9,3,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0181 : Group ([[7,5,3,2,1,0,13,12,11,10,6,9,4,8],
    [7,5,3,2,1,0,13,12,11,10,6,9,8,4],
    [7,4,3,2,1,0,13,12,11,10,6,9,8,5],
    [7,4,3,2,1,0,13,12,11,10,5,9,8,6],
    [6,4,3,2,1,0,13,12,11,10,5,9,8,7],
    [6,4,3,2,1,0,13,12,11,10,5,8,9,7],
    [6,4,3,2,1,0,13,12,11,9,5,8,10,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 398
theorem pay5_0182 : Group ([[6,4,3,2,1,0,11,10,9,7,5,8],
    [7,5,3,2,1,0,12,11,10,8,6,9,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 267
theorem pay5_0183 : Group ([[7,4,3,2,1,0,12,11,10,8,6,9,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 218
theorem pay5_0184 : Group ([[7,4,3,2,1,0,12,11,10,8,5,9,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 260
theorem pay5_0185 : Group ([[6,4,3,2,1,0,12,11,10,8,5,9,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
