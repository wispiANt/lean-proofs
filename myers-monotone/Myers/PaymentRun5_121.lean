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

-- Estimated work 400
theorem pay5_0726 : Group ([[6,4,3,2,1,12,11,0,10,9,7,8,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 172
theorem pay5_0727 : Group ([[6,4,3,2,1,12,11,0,10,8,7,9,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 354
theorem pay5_0728 : Group ([[6,4,3,2,1,11,10,9,0,8,7,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 404
theorem pay5_0729 : Group ([[7,5,4,2,1,12,11,10,0,9,8,3,6],
    [7,5,3,2,1,12,11,10,0,9,8,4,6],
    [7,4,3,2,1,12,11,10,0,9,8,5,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 180
theorem pay5_0730 : Group ([[6,4,3,2,1,12,11,10,0,9,8,5,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 252
theorem pay5_0731 : Group ([[6,4,3,2,1,12,11,10,0,9,7,8,5],
    [6,4,2,1,0,11,10,9,8,7,3,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
