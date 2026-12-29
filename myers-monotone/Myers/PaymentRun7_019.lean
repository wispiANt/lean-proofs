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

-- Estimated work 342
theorem pay7_0114 : Group ([[7,5,4,3,2,1,14,0,13,12,11,10,9,8,6]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 338
theorem pay7_0115 : Group ([[6,5,4,3,2,1,14,0,13,12,11,10,9,8,7]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 161
theorem pay7_0116 : Group ([[6,5,3,2,1,0,12,11,10,9,8,4,7]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 290
theorem pay7_0117 : Group ([[6,4,3,2,1,0,12,11,10,9,8,7,5]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 287
theorem pay7_0118 : Group ([[5,4,3,2,1,0,12,11,10,9,8,7,6]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 75
theorem pay7_0119 : Group ([[5,4,3,2,1,10,0,9,8,7,6]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
