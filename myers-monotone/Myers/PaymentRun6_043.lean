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

-- Estimated work 219
theorem pay6_0258 : Group ([[8,6,5,3,2,1,14,13,0,12,11,10,9,4,7],
    [8,6,4,3,2,1,14,13,0,12,11,10,9,5,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 208
theorem pay6_0259 : Group ([[8,5,4,3,2,1,14,13,0,12,11,10,9,6,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 338
theorem pay6_0260 : Group ([[7,5,4,3,2,1,14,13,0,12,11,10,9,6,8],
    [7,5,4,3,2,1,14,13,0,12,11,10,8,9,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 345
theorem pay6_0261 : Group ([[5,4,3,2,1,0,12,11,10,9,8,7,6]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[6,5,4,3,2,1,13,12,0,11,10,9,8,7],
    [7,6,5,3,2,1,14,13,0,12,11,10,9,4,8],
    [7,6,4,3,2,1,14,13,0,12,11,10,9,5,8],
    [7,5,4,3,2,1,14,13,0,12,11,10,9,8,6],
    [6,5,4,3,2,1,14,13,0,12,11,10,9,8,7],
    [6,5,4,3,2,1,14,13,0,12,11,10,8,9,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0262 : Word.endCheck 6 8 7 (terminal 6) [6,5,4,3,2,1,13,12,0,11,10,9,8,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 392
theorem pay6_0263 : ((Word.positions 7 [6,5,4,3,2,1,13,12,0,11,10,9,8,7]).take 9).all (Word.firstInsertion 6 8 7 (terminal 6) [6,5,4,3,2,1,13,12,0,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

end Myers.Payment
