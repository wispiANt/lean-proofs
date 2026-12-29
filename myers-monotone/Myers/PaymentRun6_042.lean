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

-- Estimated work 360
theorem pay6_0252 : Group ([[7,6,5,4,3,2,15,1,14,13,0,12,11,10,9,8],
    [8,7,6,5,3,2,16,1,15,14,0,13,12,11,10,4,9],
    [8,7,6,4,3,2,16,1,15,14,0,13,12,11,10,5,9],
    [8,7,5,4,3,2,16,1,15,14,0,13,12,11,10,6,9],
    [8,6,5,4,3,2,16,1,15,14,0,13,12,11,10,9,7],
    [7,6,5,4,3,2,16,1,15,14,0,13,12,11,10,9,8],
    [7,6,5,4,3,2,16,1,15,14,0,13,12,11,9,10,8],
    [7,6,5,4,3,2,16,1,15,14,0,13,12,10,9,11,8],
    [7,6,5,4,3,2,15,1,14,13,12,0,11,10,9,8]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 360
theorem pay6_0253 : Group ([[8,7,5,4,3,2,16,1,15,14,13,0,12,11,10,6,9],
    [8,6,5,4,3,2,16,1,15,14,13,0,12,11,10,9,7],
    [7,6,5,4,3,2,16,1,15,14,13,0,12,11,10,9,8],
    [7,6,5,3,2,1,15,0,14,13,12,11,10,9,4,8],
    [7,6,4,3,2,1,15,0,14,13,12,11,10,9,5,8],
    [7,5,4,3,2,1,15,0,14,13,12,11,10,9,8,6],
    [6,5,4,3,2,1,15,0,14,13,12,11,10,9,8,7],
    [6,5,4,3,2,1,15,0,14,13,12,11,10,9,7,8],
    [6,5,4,3,2,1,15,0,14,13,12,11,10,8,9,7]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 260
theorem pay6_0254 : Group ([[6,5,4,3,2,1,14,0,13,12,11,10,8,9,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 358
theorem pay6_0255 : Group ([[6,5,4,2,1,0,12,11,10,9,8,3,7],
    [6,5,3,2,1,0,12,11,10,9,8,4,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 349
theorem pay6_0256 : Group ([[6,4,3,2,1,0,12,11,10,9,8,7,5]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[7,5,4,3,2,1,13,12,0,11,10,9,8,6],
    [8,6,5,3,2,1,14,13,0,12,11,10,9,4,7],
    [8,6,4,3,2,1,14,13,0,12,11,10,9,5,7],
    [8,5,4,3,2,1,14,13,0,12,11,10,9,6,7],
    [7,5,4,3,2,1,14,13,0,12,11,10,9,6,8],
    [7,5,4,3,2,1,14,13,0,12,11,10,8,9,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 405
theorem pay6_0257 : Group ([[7,5,4,3,2,1,13,12,0,11,10,9,8,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
