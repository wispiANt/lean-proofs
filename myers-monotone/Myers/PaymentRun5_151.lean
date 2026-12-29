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
theorem pay5_0906 : Group ([[6,5,4,3,12,2,1,0,11,10,9,8,7],
    [7,6,5,4,13,2,1,0,12,11,10,9,8,3],
    [8,7,6,4,14,2,1,0,13,12,11,10,9,3,5],
    [8,7,5,4,14,2,1,0,13,12,11,10,9,3,6],
    [7,6,5,4,14,2,1,0,13,12,11,10,8,3,9],
    [7,6,5,3,13,2,1,0,12,11,10,9,8,4]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0907 : Group ([[8,7,5,3,14,2,1,0,13,12,11,10,9,4,6],
    [7,6,5,3,14,2,1,0,13,12,11,10,8,4,9],
    [7,6,4,3,13,2,1,0,12,11,10,9,8,5],
    [8,7,4,3,14,2,1,0,13,12,11,10,9,5,6],
    [6,5,4,3,13,2,1,0,12,11,10,9,7,8],
    [7,6,4,3,14,2,1,0,13,12,11,10,8,9,5],
    [6,5,4,3,13,2,1,0,12,11,10,8,7,9]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0908 : Group ([[7,6,4,3,14,2,1,0,13,12,11,9,8,10,5],
    [6,5,4,3,14,2,1,0,13,12,11,9,7,10,8],
    [6,5,4,3,12,2,1,11,0,10,9,8,7],
    [7,6,5,4,13,2,1,12,0,11,10,9,8,3],
    [8,7,6,4,14,2,1,13,0,12,11,10,9,3,5],
    [8,7,5,4,14,2,1,13,0,12,11,10,9,3,6],
    [7,6,5,4,14,2,1,13,0,12,11,10,8,3,9]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0909 : Group ([[7,6,5,3,13,2,1,12,0,11,10,9,8,4],
    [8,7,5,3,14,2,1,13,0,12,11,10,9,4,6],
    [7,6,5,3,14,2,1,13,0,12,11,10,8,4,9],
    [7,6,4,3,13,2,1,12,0,11,10,9,8,5],
    [8,7,4,3,14,2,1,13,0,12,11,10,9,5,6],
    [6,5,4,3,13,2,1,12,0,11,10,9,7,8],
    [7,6,4,3,14,2,1,13,0,12,11,10,8,9,5]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0910 : Group ([[6,5,4,3,13,2,1,12,0,11,10,8,7,9],
    [7,6,4,3,14,2,1,13,0,12,11,9,8,10,5],
    [6,5,4,3,14,2,1,13,0,12,11,9,7,10,8],
    [8,7,5,4,14,2,1,13,12,0,11,10,9,3,6],
    [7,6,5,3,13,2,1,12,11,0,10,9,8,4],
    [8,7,5,3,14,2,1,13,12,0,11,10,9,4,6],
    [7,6,5,3,14,2,1,13,12,0,11,10,8,4,9]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 280
theorem pay5_0911 : Group ([[7,6,4,3,13,2,1,12,11,0,10,9,8,5],
    [8,7,4,3,14,2,1,13,12,0,11,10,9,5,6],
    [6,5,4,3,13,2,1,12,11,0,10,9,7,8],
    [7,6,4,3,14,2,1,13,12,0,11,10,8,9,5],
    [7,6,4,3,14,2,1,13,12,0,11,9,8,10,5],
    [7,6,4,3,13,1,0,12,11,10,9,8,2,5],
    [6,5,4,3,13,1,0,12,11,10,9,7,2,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
