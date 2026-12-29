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

-- Estimated work 1
theorem pay6_0018 : Word.endCheck 6 8 6 (Word.listed []) [7,4,3,2,1,0,11,10,9,8,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 419
theorem pay6_0019 : ((Word.positions 6 [7,4,3,2,1,0,11,10,9,8,6,5]).take 12).all (Word.firstInsertion 6 8 6 (Word.listed []) [7,4,3,2,1,0,11,10,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 48
theorem pay6_0020 : ((Word.positions 6 [7,4,3,2,1,0,11,10,9,8,6,5]).drop 12).all (Word.firstInsertion 6 8 6 (Word.listed []) [7,4,3,2,1,0,11,10,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 381
theorem pay6_0021 : Group ([[7,4,3,2,1,0,11,10,9,8,5,6]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 159
theorem pay6_0022 : Group ([[6,4,3,2,1,0,11,10,9,8,5,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 405
theorem pay6_0023 : Group ([[7,4,3,2,1,0,12,11,10,9,6,8,5],
    [7,4,3,2,1,0,12,11,10,9,5,8,6],
    [6,4,3,2,1,0,12,11,10,9,5,8,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
