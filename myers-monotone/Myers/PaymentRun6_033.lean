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

-- Estimated work 216
theorem pay6_0198 : Group ([[6,5,4,3,2,1,0,14,13,12,11,10,8,9,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 136
theorem pay6_0199 : Group ([[6,5,4,3,2,1,12,0,11,10,9,8,7]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[8,7,5,3,2,1,14,0,13,12,11,10,9,4,6],
    [7,6,4,3,2,1,13,0,12,11,10,9,8,5],
    [8,7,4,3,2,1,14,0,13,12,11,10,9,5,6],
    [6,5,4,3,2,1,13,0,12,11,10,9,7,8],
    [7,6,4,3,2,1,14,0,13,12,11,10,8,9,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 180
theorem pay6_0200 : Group ([[8,7,5,3,2,1,14,0,13,12,11,10,9,4,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 242
theorem pay6_0201 : Group ([[7,6,4,3,2,1,13,0,12,11,10,9,8,5]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 324
theorem pay6_0202 : Group ([[8,7,4,3,2,1,14,0,13,12,11,10,9,5,6]] : List (List ℕ)) (Word.level 6 7 (Word.maxSize 6 8) 8 (Word.listed [[9,8,5,4,3,2,15,1,0,14,13,12,11,10,6,7],
    [10,8,5,4,3,2,16,1,0,15,14,13,12,11,6,7,9],
    [9,8,5,4,3,2,16,1,0,15,14,13,12,11,6,7,10],
    [9,8,5,4,3,2,16,1,0,15,14,13,12,10,6,11,7],
    [9,8,5,4,3,2,15,1,14,0,13,12,11,10,6,7],
    [10,8,5,4,3,2,16,1,15,0,14,13,12,11,6,7,9],
    [9,8,5,4,3,2,16,1,15,0,14,13,12,11,6,7,10]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 280
theorem pay6_0203 : Group ([[9,8,5,4,3,2,15,1,0,14,13,12,11,10,6,7],
    [10,8,5,4,3,2,16,1,0,15,14,13,12,11,6,7,9],
    [9,8,5,4,3,2,16,1,0,15,14,13,12,11,6,7,10],
    [9,8,5,4,3,2,16,1,0,15,14,13,12,10,6,11,7],
    [9,8,5,4,3,2,15,1,14,0,13,12,11,10,6,7],
    [10,8,5,4,3,2,16,1,15,0,14,13,12,11,6,7,9],
    [9,8,5,4,3,2,16,1,15,0,14,13,12,11,6,7,10]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

end Myers.Payment
