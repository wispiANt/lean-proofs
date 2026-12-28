module

public import Range78Part0
public import Range78Part1
public import Range78Part2

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range78 {r : ℕ} (hr : 78 ≤ r) (hu : r ≤ 84) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1363333/1000000) with hu0|h1
  · apply Range78C0.block_ok hr hu s
    norm_num [Range78C0.B,Range78C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1403333/1000000) with hu1|h2
  · apply Range78C1.block_ok hr hu s
    norm_num [Range78C1.B,Range78C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1453333/1000000) with hu2|h3
  · apply Range78C2.block_ok hr hu s
    norm_num [Range78C2.B,Range78C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1513333/1000000) with hu3|h4
  · apply Range78C3.block_ok hr hu s
    norm_num [Range78C3.B,Range78C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1573333/1000000) with hu4|h5
  · apply Range78C4.block_ok hr hu s
    norm_num [Range78C4.B,Range78C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1633333/1000000) with hu5|h6
  · apply Range78C5.block_ok hr hu s
    norm_num [Range78C5.B,Range78C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1713333/1000000) with hu6|h7
  · apply Range78C6.block_ok hr hu s
    norm_num [Range78C6.B,Range78C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1793333/1000000) with hu7|h8
  · apply Range78C7.block_ok hr hu s
    norm_num [Range78C7.B,Range78C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1873333/1000000) with hu8|h9
  · apply Range78C8.block_ok hr hu s
    norm_num [Range78C8.B,Range78C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1953333/1000000) with hu9|h10
  · apply Range78C9.block_ok hr hu s
    norm_num [Range78C9.B,Range78C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  have hu10 := s.hi
  · apply Range78C10.block_ok hr hu s
    norm_num [Range78C10.B,Range78C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
end AllColours.Bounded
