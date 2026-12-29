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

-- Estimated work 125
theorem pay9_0066 : ((Word.positions 7 [6,5,4,3,2,1,0,13,12,11,10,9,8,7]).drop 7).all (Word.firstInsertion 9 11 7 (Word.listed []) [6,5,4,3,2,1,0,13,12,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 225
theorem pay9_0067 : Group ([[7,6,5,4,3,2,1,0,14,13,12,11,10,9,8]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[9,8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7],
    [9,8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,7],
    [8,7,5,4,3,2,1,0,15,14,13,12,11,10,9,6],
    [9,8,5,4,3,2,1,0,16,15,14,13,12,11,10,6,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 302
theorem pay9_0068 : Group ([[9,8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7],
    [9,8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,7]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 295
theorem pay9_0069 : Group ([[8,7,5,4,3,2,1,0,15,14,13,12,11,10,9,6]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 271
theorem pay9_0070 : Group ([[9,8,5,4,3,2,1,0,16,15,14,13,12,11,10,6,7]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 106
theorem pay9_0071 : Group ([[8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7],
    [9,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,1,0,17,16,15,14,13,12,11,7,9],
    [9,7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,1,17,0,16,15,14,13,12,11,7,9],
    [9,7,6,4,3,2,1,0,16,15,14,13,12,11,10,5,8],
    [9,7,5,4,3,2,1,0,16,15,14,13,12,11,10,6,8],
    [9,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7,9],
    [8,6,5,4,3,2,1,0,16,15,14,13,12,11,9,10,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
