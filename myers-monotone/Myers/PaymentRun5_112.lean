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
theorem pay5_0672 : Group ([[8,6,4,3,2,14,1,0,13,12,11,10,9,5,7],
    [8,5,4,3,2,14,1,0,13,12,11,10,9,6,7],
    [7,5,4,3,2,14,1,0,13,12,11,10,9,6,8],
    [7,5,4,3,2,14,1,0,13,12,11,10,8,9,6],
    [7,5,4,3,2,14,1,0,13,12,11,9,8,10,6],
    [7,5,4,3,2,13,1,12,0,11,10,9,8,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0673 : Group ([[8,6,5,4,3,14,1,13,0,12,11,10,2,9,7],
    [8,6,5,4,2,14,1,13,0,12,11,10,3,9,7],
    [8,6,5,4,2,14,1,13,0,12,11,10,9,3,7],
    [8,6,5,3,2,14,1,13,0,12,11,10,9,4,7],
    [8,6,4,3,2,14,1,13,0,12,11,10,9,5,7],
    [8,5,4,3,2,14,1,13,0,12,11,10,9,6,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0674 : Group ([[7,5,4,3,2,14,1,13,0,12,11,10,9,6,8],
    [7,5,4,3,2,14,1,13,0,12,11,10,8,9,6],
    [7,5,4,3,2,14,1,13,0,12,11,9,8,10,6],
    [7,5,4,3,2,13,1,12,11,0,10,9,8,6],
    [8,6,5,4,3,14,1,13,12,0,11,10,2,9,7],
    [8,6,5,4,2,14,1,13,12,0,11,10,9,3,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0675 : Group ([[8,6,5,3,2,14,1,13,12,0,11,10,9,4,7],
    [8,6,4,3,2,14,1,13,12,0,11,10,9,5,7],
    [8,5,4,3,2,14,1,13,12,0,11,10,9,6,7],
    [7,5,4,3,2,14,1,13,12,0,11,10,9,6,8],
    [7,5,4,3,2,14,1,13,12,0,11,10,8,9,6],
    [7,5,4,3,2,14,1,13,12,0,11,9,8,10,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0676 : Group ([[7,5,4,3,2,13,0,12,11,10,9,1,8,6],
    [8,6,5,3,2,14,0,13,12,11,10,1,9,4,7],
    [8,6,4,3,2,14,0,13,12,11,10,1,9,5,7],
    [7,5,4,3,2,14,0,13,12,11,10,1,8,9,6],
    [7,5,4,3,2,14,0,13,12,11,9,1,8,10,6],
    [7,5,4,3,1,13,0,12,11,10,9,2,8,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0677 : Group ([[7,5,4,3,1,13,0,12,11,10,9,8,2,6],
    [8,6,5,3,1,14,0,13,12,11,10,9,2,4,7],
    [7,5,4,3,1,14,0,13,12,11,9,8,2,10,6],
    [7,5,4,2,1,13,0,12,11,10,9,8,3,6],
    [7,5,3,2,1,13,0,12,11,10,9,8,4,6],
    [7,4,3,2,1,13,0,12,11,10,9,8,5,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
