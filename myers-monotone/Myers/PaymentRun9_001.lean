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

-- Estimated work 224
theorem pay9_0006 : Group ([[2,1,0,5,4,3],
    [3,2,1,0,6,5,4]] : List (List ℕ)) (run 9 11 3 8) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 84
theorem pay9_0007 : Group ([[4,2,1,0,7,6,5,3]] : List (List ℕ)) (Word.level 9 3 (Word.maxSize 9 4) 11 (Word.listed [[4,2,1,0,7,6,5,3],
    [5,3,2,1,0,8,7,6,4],
    [5,3,2,1,8,0,7,6,4],
    [5,3,1,0,8,7,6,2,4],
    [5,2,1,0,8,7,6,3,4],
    [4,2,1,0,8,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 194
theorem pay9_0008 : Group ([[4,2,1,0,7,6,5,3]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 269
theorem pay9_0009 : Group ([[5,3,2,1,0,8,7,6,4]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 283
theorem pay9_0010 : Group ([[5,3,2,1,8,0,7,6,4],
    [5,3,1,0,8,7,6,2,4]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 287
theorem pay9_0011 : Group ([[5,2,1,0,8,7,6,3,4],
    [4,2,1,0,8,7,6,3,5]] : List (List ℕ)) (run 9 11 4 7) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
