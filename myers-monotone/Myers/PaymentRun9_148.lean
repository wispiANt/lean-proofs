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

-- Estimated work 331
theorem pay9_0888 : Group ([[5,3,2,1,9,0,8,7,6,4]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 151
theorem pay9_0889 : Group ([[6,4,2,1,10,0,9,8,7,3,5]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 208
theorem pay9_0890 : Group ([[6,3,2,1,10,0,9,8,7,4,5]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 233
theorem pay9_0891 : Group ([[5,3,2,1,10,0,9,8,7,4,6]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 52
theorem pay9_0892 : Group ([[4,3,2,1,9,0,8,7,6,5]] : List (List ℕ)) (Word.level 9 4 (Word.maxSize 9 5) 11 (Word.listed [[4,3,2,1,9,0,8,7,6,5],
    [5,4,2,1,10,0,9,8,7,3,6],
    [5,3,2,1,10,0,9,8,7,6,4],
    [4,3,2,1,10,0,9,8,7,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 287
theorem pay9_0893 : Group ([[4,3,2,1,9,0,8,7,6,5]] : List (List ℕ)) (run 9 11 5 6) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
