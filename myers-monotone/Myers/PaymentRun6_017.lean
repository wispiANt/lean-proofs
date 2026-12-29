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

-- Estimated work 174
theorem pay6_0102 : Group ([[8,7,5,4,3,2,1,0,14,13,12,11,10,9,6]] : List (List ℕ)) (Word.level 6 7 (Word.maxSize 6 8) 8 (Word.listed [[10,9,6,5,4,3,2,1,0,16,15,14,13,12,11,8,7],
    [10,9,6,5,4,3,2,1,0,16,15,14,13,12,11,7,8],
    [10,9,6,5,4,3,2,1,16,0,15,14,13,12,11,8,7],
    [10,9,6,5,4,3,2,1,16,0,15,14,13,12,11,7,8],
    [9,8,5,4,3,2,1,0,15,14,13,12,11,10,7,6],
    [10,9,5,4,3,2,1,0,16,15,14,13,12,11,7,6,8],
    [9,8,5,4,3,2,1,0,15,14,13,12,11,10,6,7],
    [8,7,5,4,3,2,1,0,15,14,13,12,11,9,6,10],
    [9,8,5,4,3,2,1,0,16,15,14,13,12,10,6,11,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 360
theorem pay6_0103 : Group ([[10,9,6,5,4,3,2,1,0,16,15,14,13,12,11,8,7],
    [10,9,6,5,4,3,2,1,0,16,15,14,13,12,11,7,8],
    [10,9,6,5,4,3,2,1,16,0,15,14,13,12,11,8,7],
    [10,9,6,5,4,3,2,1,16,0,15,14,13,12,11,7,8],
    [9,8,5,4,3,2,1,0,15,14,13,12,11,10,7,6],
    [10,9,5,4,3,2,1,0,16,15,14,13,12,11,7,6,8],
    [9,8,5,4,3,2,1,0,15,14,13,12,11,10,6,7],
    [8,7,5,4,3,2,1,0,15,14,13,12,11,9,6,10],
    [9,8,5,4,3,2,1,0,16,15,14,13,12,10,6,11,7]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 288
theorem pay6_0104 : Group ([[8,7,5,4,3,2,1,14,0,13,12,11,10,9,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 144
theorem pay6_0105 : Group ([[8,7,5,3,2,1,0,14,13,12,11,10,9,4,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 191
theorem pay6_0106 : Group ([[7,6,4,3,2,1,0,13,12,11,10,9,8,5]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 263
theorem pay6_0107 : Group ([[8,7,4,3,2,1,0,14,13,12,11,10,9,5,6]] : List (List ℕ)) (Word.level 6 7 (Word.maxSize 6 8) 8 (Word.listed [[9,8,5,4,3,2,1,15,14,0,13,12,11,10,6,7],
    [10,8,5,4,3,2,1,16,15,0,14,13,12,11,6,7,9],
    [9,8,5,4,3,2,1,16,15,0,14,13,12,11,6,7,10],
    [9,8,5,4,3,2,1,16,15,0,14,13,12,10,6,11,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
