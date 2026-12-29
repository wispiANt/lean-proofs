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
theorem pay5_0684 : Group ([[7,6,4,3,2,14,1,0,13,12,11,10,9,5,8],
    [7,5,4,3,2,14,1,0,13,12,11,10,9,8,6],
    [6,5,4,3,2,14,1,0,13,12,11,10,9,8,7],
    [6,5,4,3,2,14,1,0,13,12,11,10,8,9,7],
    [6,5,4,3,2,14,1,0,13,12,11,9,8,10,7],
    [6,5,4,3,2,13,1,12,0,11,10,9,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0685 : Group ([[7,6,5,4,3,14,1,13,0,12,11,10,2,9,8],
    [7,6,5,4,2,14,1,13,0,12,11,10,3,9,8],
    [7,6,5,4,2,14,1,13,0,12,11,10,9,3,8],
    [7,6,5,3,2,14,1,13,0,12,11,10,9,4,8],
    [7,6,4,3,2,14,1,13,0,12,11,10,9,5,8],
    [7,5,4,3,2,14,1,13,0,12,11,10,9,8,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0686 : Group ([[6,5,4,3,2,14,1,13,0,12,11,10,9,8,7],
    [6,5,4,3,2,14,1,13,0,12,11,10,8,9,7],
    [6,5,4,3,2,14,1,13,0,12,11,9,8,10,7],
    [6,5,4,3,2,13,1,12,11,0,10,9,8,7],
    [7,6,5,4,3,14,1,13,12,0,11,10,2,9,8],
    [7,6,5,4,2,14,1,13,12,0,11,10,9,3,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0687 : Group ([[7,6,5,3,2,14,1,13,12,0,11,10,9,4,8],
    [7,6,4,3,2,14,1,13,12,0,11,10,9,5,8],
    [7,5,4,3,2,14,1,13,12,0,11,10,9,8,6],
    [6,5,4,3,2,14,1,13,12,0,11,10,9,8,7],
    [6,5,4,3,2,14,1,13,12,0,11,10,8,9,7],
    [6,5,4,3,2,14,1,13,12,0,11,9,8,10,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0688 : Group ([[6,5,4,3,2,13,0,12,11,10,9,1,8,7],
    [7,6,5,3,2,14,0,13,12,11,10,1,9,4,8],
    [7,6,4,3,2,14,0,13,12,11,10,1,9,5,8],
    [6,5,4,3,2,14,0,13,12,11,10,1,8,9,7],
    [6,5,4,3,2,14,0,13,12,11,9,1,8,10,7],
    [6,5,4,3,1,13,0,12,11,10,9,2,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0689 : Group ([[6,5,4,3,1,13,0,12,11,10,9,8,2,7],
    [7,6,5,3,1,14,0,13,12,11,10,9,2,4,8],
    [6,5,4,3,1,14,0,13,12,11,9,8,2,10,7],
    [6,5,4,2,1,13,0,12,11,10,9,8,3,7],
    [6,5,3,2,1,13,0,12,11,10,9,8,4,7],
    [6,4,3,2,1,13,0,12,11,10,9,8,7,5]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

end Myers.Payment
