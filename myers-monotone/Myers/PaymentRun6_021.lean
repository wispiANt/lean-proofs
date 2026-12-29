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

-- Estimated work 320
theorem pay6_0126 : Group ([[10,8,6,5,3,2,1,0,16,15,14,13,12,11,9,4,7],
    [10,7,6,5,3,2,1,0,16,15,14,13,12,11,9,4,8],
    [10,7,6,5,3,2,1,0,16,15,14,13,12,11,8,4,9],
    [9,7,6,5,3,2,1,0,16,15,14,13,12,11,8,4,10],
    [9,7,6,4,3,2,1,0,15,14,13,12,11,10,8,5],
    [10,8,6,4,3,2,1,0,16,15,14,13,12,11,9,5,7],
    [10,7,6,4,3,2,1,0,16,15,14,13,12,11,9,5,8],
    [10,7,6,4,3,2,1,0,16,15,14,13,12,11,8,5,9]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 320
theorem pay6_0127 : Group ([[9,7,6,4,3,2,1,0,16,15,14,13,12,11,8,5,10],
    [9,7,5,4,3,2,1,0,15,14,13,12,11,10,8,6],
    [10,7,5,4,3,2,1,0,16,15,14,13,12,11,9,6,8],
    [10,7,5,4,3,2,1,0,16,15,14,13,12,11,8,6,9],
    [9,7,5,4,3,2,1,0,16,15,14,13,12,11,8,6,10],
    [9,6,5,4,3,2,1,0,15,14,13,12,11,10,8,7],
    [9,6,5,4,3,2,1,0,15,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,0,15,14,13,12,11,10,7,9]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 320
theorem pay6_0128 : Group ([[9,6,5,4,3,2,1,0,16,15,14,13,12,11,8,10,7],
    [9,6,5,4,3,2,1,0,16,15,14,13,12,11,7,10,8],
    [8,6,5,4,3,2,1,0,16,15,14,13,12,11,7,10,9],
    [8,6,5,4,3,2,1,0,15,14,13,12,11,9,7,10],
    [9,7,5,4,3,2,1,0,16,15,14,13,12,10,8,11,6],
    [9,6,5,4,3,2,1,0,16,15,14,13,12,10,8,11,7],
    [9,6,5,4,3,2,1,0,16,15,14,13,12,10,7,11,8],
    [8,6,5,4,3,2,1,0,16,15,14,13,12,10,7,11,9]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 141
theorem pay6_0129 : Group ([[9,7,6,4,3,2,1,0,15,14,13,12,11,10,5,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 414
theorem pay6_0130 : Group ([[9,7,5,4,3,2,1,0,15,14,13,12,11,10,6,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 176
theorem pay6_0131 : Group ([[8,6,5,4,3,2,1,0,15,14,13,12,11,9,10,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
