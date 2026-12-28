module

public import Range56Part0
public import Range56Part1
public import Range56Part2

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range56 {r : ℕ} (hr : 56 ≤ r) (hu : r ≤ 58) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1363333/1000000) with hu0|h1
  · apply Range56C0.block_ok hr hu s
    norm_num [Range56C0.B,Range56C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1403333/1000000) with hu1|h2
  · apply Range56C1.block_ok hr hu s
    norm_num [Range56C1.B,Range56C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1443333/1000000) with hu2|h3
  · apply Range56C2.block_ok hr hu s
    norm_num [Range56C2.B,Range56C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1493333/1000000) with hu3|h4
  · apply Range56C3.block_ok hr hu s
    norm_num [Range56C3.B,Range56C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1543333/1000000) with hu4|h5
  · apply Range56C4.block_ok hr hu s
    norm_num [Range56C4.B,Range56C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1603333/1000000) with hu5|h6
  · apply Range56C5.block_ok hr hu s
    norm_num [Range56C5.B,Range56C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1663333/1000000) with hu6|h7
  · apply Range56C6.block_ok hr hu s
    norm_num [Range56C6.B,Range56C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1723333/1000000) with hu7|h8
  · apply Range56C7.block_ok hr hu s
    norm_num [Range56C7.B,Range56C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1803333/1000000) with hu8|h9
  · apply Range56C8.block_ok hr hu s
    norm_num [Range56C8.B,Range56C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1883333/1000000) with hu9|h10
  · apply Range56C9.block_ok hr hu s
    norm_num [Range56C9.B,Range56C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1963333/1000000) with hu10|h11
  · apply Range56C10.block_ok hr hu s
    norm_num [Range56C10.B,Range56C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  have hu11 := s.hi
  · apply Range56C11.block_ok hr hu s
    norm_num [Range56C11.B,Range56C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
end AllColours.Bounded
