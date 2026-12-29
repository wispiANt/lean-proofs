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

-- Estimated work 196
theorem pay4_0060 : Group ([[6,4,2,1,9,0,8,7,3,5],
    [5,3,2,0,8,7,6,1,4],
    [5,3,1,0,8,7,6,2,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 180
theorem pay4_0061 : Group ([[5,2,1,0,8,7,6,3,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,3,2,1,9,8,0,7,4,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0062 : Word.endCheck 4 8 5 (terminal 4) [6,3,2,1,9,8,0,7,4,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 389
theorem pay4_0063 : ((Word.positions 5 [6,3,2,1,9,8,0,7,4,5]).take 9).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,9,8,0,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 203
theorem pay4_0064 : ((Word.positions 5 [6,3,2,1,9,8,0,7,4,5]).drop 9).all (Word.firstInsertion 4 8 5 (terminal 4) [6,3,2,1,9,8,0,7,4,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 213
theorem pay4_0065 : Group ([[4,2,1,0,8,7,6,3,5]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,3,2,1,9,8,0,7,4,6],
    [6,3,2,1,10,9,0,8,5,7,4],
    [6,3,2,1,10,9,0,8,4,7,5],
    [5,3,2,1,10,9,0,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
