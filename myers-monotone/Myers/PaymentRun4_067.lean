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

-- Estimated work 414
theorem pay4_0402 : Group ([[3,5,6,0,7,1,4,2],
    [4,6,7,0,8,1,5,2,3],
    [3,6,7,0,8,1,5,2,4],
    [3,6,7,0,8,1,4,2,5]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 203
theorem pay4_0403 : Group ([[2,5,6,0,7,1,4,3]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 278
theorem pay4_0404 : Group ([[2,5,6,0,7,1,3,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
