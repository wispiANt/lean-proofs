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

-- Estimated work 44
theorem pay6_0264 : ((Word.positions 7 [6,5,4,3,2,1,13,12,0,11,10,9,8,7]).drop 9).all (Word.firstInsertion 6 8 7 (terminal 6) [6,5,4,3,2,1,13,12,0,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 251
theorem pay6_0265 : Group ([[7,6,5,3,2,1,14,13,0,12,11,10,9,4,8],
    [7,6,4,3,2,1,14,13,0,12,11,10,9,5,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 417
theorem pay6_0266 : Group ([[7,5,4,3,2,1,14,13,0,12,11,10,9,8,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 414
theorem pay6_0267 : Group ([[6,5,4,3,2,1,14,13,0,12,11,10,9,8,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 104
theorem pay6_0268 : Group ([[6,5,4,3,2,1,14,13,0,12,11,10,8,9,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 138
theorem pay6_0269 : Group ([[5,4,3,2,1,0,12,11,10,9,7,8,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
