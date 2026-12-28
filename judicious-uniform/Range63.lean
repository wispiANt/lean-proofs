module

public import Range63Part0
public import Range63Part1
public import Range63Part2

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range63 {r : ℕ} (hr : 63 ≤ r) (hu : r ≤ 66) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1363333/1000000) with hu0|h1
  · apply Range63C0.block_ok hr hu s
    norm_num [Range63C0.B,Range63C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1403333/1000000) with hu1|h2
  · apply Range63C1.block_ok hr hu s
    norm_num [Range63C1.B,Range63C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1453333/1000000) with hu2|h3
  · apply Range63C2.block_ok hr hu s
    norm_num [Range63C2.B,Range63C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1513333/1000000) with hu3|h4
  · apply Range63C3.block_ok hr hu s
    norm_num [Range63C3.B,Range63C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1573333/1000000) with hu4|h5
  · apply Range63C4.block_ok hr hu s
    norm_num [Range63C4.B,Range63C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1633333/1000000) with hu5|h6
  · apply Range63C5.block_ok hr hu s
    norm_num [Range63C5.B,Range63C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1713333/1000000) with hu6|h7
  · apply Range63C6.block_ok hr hu s
    norm_num [Range63C6.B,Range63C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1793333/1000000) with hu7|h8
  · apply Range63C7.block_ok hr hu s
    norm_num [Range63C7.B,Range63C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1873333/1000000) with hu8|h9
  · apply Range63C8.block_ok hr hu s
    norm_num [Range63C8.B,Range63C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1953333/1000000) with hu9|h10
  · apply Range63C9.block_ok hr hu s
    norm_num [Range63C9.B,Range63C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  have hu10 := s.hi
  · apply Range63C10.block_ok hr hu s
    norm_num [Range63C10.B,Range63C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
end AllColours.Bounded
