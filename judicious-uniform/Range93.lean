module

public import Range93Part0
public import Range93Part1
public import Range93Part2

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range93 {r : ℕ} (hr : 93 ≤ r) (hu : r ≤ 102) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1363333/1000000) with hu0|h1
  · apply Range93C0.block_ok hr hu s
    norm_num [Range93C0.B,Range93C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1403333/1000000) with hu1|h2
  · apply Range93C1.block_ok hr hu s
    norm_num [Range93C1.B,Range93C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1453333/1000000) with hu2|h3
  · apply Range93C2.block_ok hr hu s
    norm_num [Range93C2.B,Range93C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1513333/1000000) with hu3|h4
  · apply Range93C3.block_ok hr hu s
    norm_num [Range93C3.B,Range93C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1573333/1000000) with hu4|h5
  · apply Range93C4.block_ok hr hu s
    norm_num [Range93C4.B,Range93C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1633333/1000000) with hu5|h6
  · apply Range93C5.block_ok hr hu s
    norm_num [Range93C5.B,Range93C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1713333/1000000) with hu6|h7
  · apply Range93C6.block_ok hr hu s
    norm_num [Range93C6.B,Range93C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1793333/1000000) with hu7|h8
  · apply Range93C7.block_ok hr hu s
    norm_num [Range93C7.B,Range93C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1873333/1000000) with hu8|h9
  · apply Range93C8.block_ok hr hu s
    norm_num [Range93C8.B,Range93C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1953333/1000000) with hu9|h10
  · apply Range93C9.block_ok hr hu s
    norm_num [Range93C9.B,Range93C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  have hu10 := s.hi
  · apply Range93C10.block_ok hr hu s
    norm_num [Range93C10.B,Range93C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
end AllColours.Bounded
