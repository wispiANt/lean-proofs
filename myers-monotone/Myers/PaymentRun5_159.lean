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

-- Estimated work 206
theorem pay5_0954 : Group ([[5,4,3,2,12,1,11,0,10,9,7,8,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 279
theorem pay5_0955 : Group ([[5,4,3,2,11,1,10,9,0,8,7,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 203
theorem pay5_0956 : Group ([[6,5,3,2,12,1,11,10,0,9,8,4,7],
    [6,4,3,2,12,1,11,10,0,9,8,7,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 242
theorem pay5_0957 : Group ([[5,4,3,2,12,1,11,10,0,9,8,7,6],
    [5,4,2,1,11,0,10,9,8,7,3,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 187
theorem pay5_0958 : Group ([[4,3,2,1,10,0,9,8,6,7,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 372
theorem pay5_0959 : Group ([[4,3,2,0,8,7,6,1,5],
    [4,3,1,0,8,7,6,2,5]] : List (List ℕ)) (run 5 14 4 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
