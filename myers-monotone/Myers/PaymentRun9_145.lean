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

-- Estimated work 287
theorem pay9_0870 : Group ([[5,4,3,2,1,0,12,11,10,9,8,7,6]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 75
theorem pay9_0871 : Group ([[5,4,3,2,1,10,0,9,8,7,6]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 56
theorem pay9_0872 : Group ([[6,4,3,2,1,11,0,10,9,8,7,5]] : List (List ℕ)) (Word.level 9 5 (Word.maxSize 9 6) 11 (Word.listed [[6,4,3,2,1,11,0,10,9,8,7,5],
    [7,5,3,2,1,12,0,11,10,9,8,4,6],
    [7,4,3,2,1,12,0,11,10,9,8,5,6],
    [6,4,3,2,1,12,0,11,10,9,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 402
theorem pay9_0873 : Group ([[6,4,3,2,1,11,0,10,9,8,7,5]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 177
theorem pay9_0874 : Group ([[7,5,3,2,1,12,0,11,10,9,8,4,6]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 222
theorem pay9_0875 : Group ([[7,4,3,2,1,12,0,11,10,9,8,5,6]] : List (List ℕ)) (run 9 11 6 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
