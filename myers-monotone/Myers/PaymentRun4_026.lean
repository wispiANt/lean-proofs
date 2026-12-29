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

-- Estimated work 396
theorem pay4_0156 : Group ([[5,4,3,2,1,11,0,10,9,8,7,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 149
theorem pay4_0157 : Group ([[5,4,3,2,1,11,0,10,9,7,8,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 230
theorem pay4_0158 : Group ([[5,4,3,1,0,10,9,8,7,2,6]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[7,5,4,2,1,12,11,0,10,9,3,8,6],
    [6,5,4,2,1,12,11,0,10,9,3,8,7],
    [6,5,3,1,0,11,10,9,8,2,7,4],
    [6,4,3,1,0,11,10,9,8,2,7,5],
    [5,4,3,1,0,11,10,9,8,2,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay4_0159 : Group ([[7,5,4,2,1,12,11,0,10,9,3,8,6],
    [6,5,4,2,1,12,11,0,10,9,3,8,7],
    [6,5,3,1,0,11,10,9,8,2,7,4],
    [6,4,3,1,0,11,10,9,8,2,7,5],
    [5,4,3,1,0,11,10,9,8,2,7,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0160 : Word.endCheck 4 8 5 (Word.listed [[5,4,2,1,0,10,9,8,7,3,6],
    [6,5,3,2,1,11,10,0,9,8,4,7],
    [7,6,3,2,1,12,11,0,10,9,5,4,8],
    [7,6,3,2,1,12,11,0,10,9,4,8,5],
    [7,5,3,2,1,12,11,0,10,9,4,8,6],
    [6,5,3,2,1,12,11,0,10,9,4,8,7],
    [6,5,3,2,1,12,11,0,10,8,4,9,7],
    [6,5,3,2,1,11,10,9,0,8,4,7],
    [7,6,3,2,1,12,11,10,0,9,4,8,5],
    [7,5,3,2,1,12,11,10,0,9,4,8,6],
    [6,5,3,2,1,12,11,10,0,9,4,8,7],
    [6,5,2,1,0,11,10,9,8,3,7,4],
    [6,4,2,1,0,11,10,9,8,3,7,5],
    [5,4,2,1,0,11,10,9,8,3,7,6],
    [5,4,2,1,0,11,10,9,8,3,6,7],
    [5,4,2,1,0,11,10,9,7,3,8,6]]) [5,4,2,1,0,10,9,8,7,3,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 392
theorem pay4_0161 : ((Word.positions 5 [5,4,2,1,0,10,9,8,7,3,6]).take 13).all (Word.firstInsertion 4 8 5 (Word.listed [[5,4,2,1,0,10,9,8,7,3,6],
    [6,5,3,2,1,11,10,0,9,8,4,7],
    [7,6,3,2,1,12,11,0,10,9,5,4,8],
    [7,6,3,2,1,12,11,0,10,9,4,8,5],
    [7,5,3,2,1,12,11,0,10,9,4,8,6],
    [6,5,3,2,1,12,11,0,10,9,4,8,7],
    [6,5,3,2,1,12,11,0,10,8,4,9,7],
    [6,5,3,2,1,11,10,9,0,8,4,7],
    [7,6,3,2,1,12,11,10,0,9,4,8,5],
    [7,5,3,2,1,12,11,10,0,9,4,8,6],
    [6,5,3,2,1,12,11,10,0,9,4,8,7],
    [6,5,2,1,0,11,10,9,8,3,7,4],
    [6,4,2,1,0,11,10,9,8,3,7,5],
    [5,4,2,1,0,11,10,9,8,3,7,6],
    [5,4,2,1,0,11,10,9,8,3,6,7],
    [5,4,2,1,0,11,10,9,7,3,8,6]]) [5,4,2,1,0,10,9,8,7,3,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
