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

-- Estimated work 277
theorem pay6_0084 : Group ([[8,5,4,3,2,1,14,0,13,12,11,10,7,9,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 279
theorem pay6_0085 : Group ([[8,5,4,3,2,1,14,0,13,12,11,10,6,9,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 328
theorem pay6_0086 : Group ([[7,5,4,3,2,1,14,0,13,12,11,10,6,9,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 372
theorem pay6_0087 : Group ([[8,6,4,3,2,1,13,0,12,11,10,9,5,7],
    [7,5,4,2,1,0,12,11,10,9,8,3,6],
    [7,5,3,2,1,0,12,11,10,9,8,4,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 234
theorem pay6_0088 : Group ([[7,4,3,2,1,0,12,11,10,9,8,5,6]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[8,5,4,3,2,1,13,12,0,11,10,9,6,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0089 : Word.endCheck 6 8 7 (terminal 6) [8,5,4,3,2,1,13,12,0,11,10,9,6,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

end Myers.Payment
