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

-- Estimated work 167
theorem pay6_0318 : Group ([[6,5,4,3,2,14,1,13,0,12,11,10,9,8,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 149
theorem pay6_0319 : Group ([[5,4,3,2,1,12,0,11,10,9,7,8,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 147
theorem pay6_0320 : Group ([[5,4,2,1,0,10,9,8,7,3,6]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 172
theorem pay6_0321 : Group ([[5,3,2,1,0,10,9,8,7,6,4]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[6,4,3,2,1,11,10,0,9,8,7,5],
    [7,5,3,2,1,12,11,0,10,9,8,4,6],
    [7,4,3,2,1,12,11,0,10,9,8,5,6],
    [6,4,3,2,1,12,11,0,10,9,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 313
theorem pay6_0322 : Group ([[6,4,3,2,1,11,10,0,9,8,7,5],
    [7,5,3,2,1,12,11,0,10,9,8,4,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 229
theorem pay6_0323 : Group ([[7,4,3,2,1,12,11,0,10,9,8,5,6],
    [6,4,3,2,1,12,11,0,10,9,8,5,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
