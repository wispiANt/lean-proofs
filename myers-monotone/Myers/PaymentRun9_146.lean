module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.WordWalk
public import Myers.WordFront
public import Myers.WordScan
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 259
theorem pay9_0876 : Group ([[6,4,3,2,1,12,0,11,10,9,8,5,7]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 56
theorem pay9_0877 : Group ([[5,4,3,2,1,11,0,10,9,8,7,6]] : List (List ℕ)) (Word.level 9 5 (Word.maxSize 9 6) 11 (Word.listed [[5,4,3,2,1,11,0,10,9,8,7,6],
    [6,5,3,2,1,12,0,11,10,9,8,4,7],
    [6,4,3,2,1,12,0,11,10,9,8,7,5],
    [5,4,3,2,1,12,0,11,10,9,8,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0878 : Word.endCheck 9 11 6 (Word.listed []) [5,4,3,2,1,11,0,10,9,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 411
theorem pay9_0879 : ((Word.positions 6 [5,4,3,2,1,11,0,10,9,8,7,6]).take 8).all (Word.firstInsertion 9 11 6 (Word.listed []) [5,4,3,2,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 109
theorem pay9_0880 : ((Word.positions 6 [5,4,3,2,1,11,0,10,9,8,7,6]).drop 8).all (Word.firstInsertion 9 11 6 (Word.listed []) [5,4,3,2,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 207
theorem pay9_0881 : Group ([[6,5,3,2,1,12,0,11,10,9,8,4,7]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
