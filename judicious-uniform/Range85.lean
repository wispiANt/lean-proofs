module

public import Range85Part0
public import Range85Part1
public import Range85Part2

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range85 {r : ℕ} (hr : 85 ≤ r) (hu : r ≤ 92) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1363333/1000000) with hu0|h1
  · apply Range85C0.block_ok hr hu s
    norm_num [Range85C0.B,Range85C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1403333/1000000) with hu1|h2
  · apply Range85C1.block_ok hr hu s
    norm_num [Range85C1.B,Range85C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1453333/1000000) with hu2|h3
  · apply Range85C2.block_ok hr hu s
    norm_num [Range85C2.B,Range85C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1513333/1000000) with hu3|h4
  · apply Range85C3.block_ok hr hu s
    norm_num [Range85C3.B,Range85C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1573333/1000000) with hu4|h5
  · apply Range85C4.block_ok hr hu s
    norm_num [Range85C4.B,Range85C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1633333/1000000) with hu5|h6
  · apply Range85C5.block_ok hr hu s
    norm_num [Range85C5.B,Range85C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1713333/1000000) with hu6|h7
  · apply Range85C6.block_ok hr hu s
    norm_num [Range85C6.B,Range85C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1793333/1000000) with hu7|h8
  · apply Range85C7.block_ok hr hu s
    norm_num [Range85C7.B,Range85C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1873333/1000000) with hu8|h9
  · apply Range85C8.block_ok hr hu s
    norm_num [Range85C8.B,Range85C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1973333/1000000) with hu9|h10
  · apply Range85C9.block_ok hr hu s
    norm_num [Range85C9.B,Range85C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  have hu10 := s.hi
  · apply Range85C10.block_ok hr hu s
    norm_num [Range85C10.B,Range85C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
end AllColours.Bounded
