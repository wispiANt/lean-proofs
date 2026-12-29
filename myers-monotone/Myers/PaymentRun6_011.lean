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

-- Estimated work 212
theorem pay6_0066 : Group ([[8,5,4,3,2,1,0,14,13,12,11,10,7,9,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 238
theorem pay6_0067 : Group ([[8,5,4,3,2,1,0,14,13,12,11,10,6,9,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 271
theorem pay6_0068 : Group ([[7,5,4,3,2,1,0,14,13,12,11,10,6,9,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 77
theorem pay6_0069 : Group ([[8,6,4,3,2,1,0,13,12,11,10,9,5,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 200
theorem pay6_0070 : Group ([[7,5,4,3,2,1,12,0,11,10,9,8,6]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[8,6,4,3,2,1,13,0,12,11,10,9,7,5],
    [9,6,4,3,2,1,14,0,13,12,11,10,8,5,7],
    [9,6,4,3,2,1,14,0,13,12,11,10,7,5,8],
    [8,6,4,3,2,1,14,0,13,12,11,10,7,5,9],
    [8,5,4,3,2,1,13,0,12,11,10,9,7,6],
    [8,5,4,3,2,1,13,0,12,11,10,9,6,7],
    [7,5,4,3,2,1,13,0,12,11,10,9,6,8],
    [8,5,4,3,2,1,14,0,13,12,11,10,7,9,6],
    [8,5,4,3,2,1,14,0,13,12,11,10,6,9,7],
    [7,5,4,3,2,1,14,0,13,12,11,10,6,9,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 246
theorem pay6_0071 : Group ([[8,6,4,3,2,1,13,0,12,11,10,9,7,5]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
