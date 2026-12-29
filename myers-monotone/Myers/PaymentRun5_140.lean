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

-- Estimated work 280
theorem pay5_0840 : Group ([[9,7,4,3,14,2,1,13,0,12,11,10,5,6,8],
    [8,7,4,3,14,2,1,13,0,12,11,10,5,6,9],
    [8,7,4,3,14,2,1,13,0,12,11,9,5,10,6],
    [8,7,3,2,13,1,0,12,11,10,9,4,5,6],
    [8,6,3,2,13,1,0,12,11,10,9,4,5,7],
    [7,6,3,2,13,1,0,12,11,10,9,4,5,8],
    [7,6,3,2,13,1,0,12,11,10,8,4,9,5]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 327
theorem pay5_0841 : Group ([[5,4,3,2,11,1,0,10,9,8,6,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 368
theorem pay5_0842 : Group ([[6,5,3,2,12,1,0,11,10,9,7,8,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 120
theorem pay5_0843 : Group ([[7,6,4,2,12,1,11,0,10,9,8,3,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 216
theorem pay5_0844 : Group ([[6,5,3,2,11,1,10,0,9,8,7,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 265
theorem pay5_0845 : Group ([[7,6,3,2,12,1,11,0,10,9,8,4,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
