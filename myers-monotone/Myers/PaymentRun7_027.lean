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

-- Estimated work 47
theorem pay7_0162 : Group ([[2,4,5,0,1,3]] : List (List ℕ)) (Word.level 7 2 (Word.maxSize 7 3) 3 (Word.listed [[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3],
    [2,4,6,0,1,5,3],
    [2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 244
theorem pay7_0163 : Group ([[2,4,5,0,1,3],
    [3,5,6,0,1,4,2],
    [2,5,6,0,1,4,3]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 290
theorem pay7_0164 : Group ([[2,4,6,0,1,5,3],
    [2,4,5,6,0,1,3],
    [2,4,5,0,6,1,3]] : List (List ℕ)) (run 7 3 3 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
