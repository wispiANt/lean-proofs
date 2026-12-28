module

public import Range50Part0
public import Range50Part1
public import Range50Part2
public import Range50Part3
public import Range50Part4

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range50 {r : ℕ} (hr : 50 ≤ r) (hu : r ≤ 52) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1348333/1000000) with hu0|h1
  · apply Range50C0.block_ok hr hu s
    norm_num [Range50C0.B,Range50C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1368333/1000000) with hu1|h2
  · apply Range50C1.block_ok hr hu s
    norm_num [Range50C1.B,Range50C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1388333/1000000) with hu2|h3
  · apply Range50C2.block_ok hr hu s
    norm_num [Range50C2.B,Range50C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1408333/1000000) with hu3|h4
  · apply Range50C3.block_ok hr hu s
    norm_num [Range50C3.B,Range50C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1428333/1000000) with hu4|h5
  · apply Range50C4.block_ok hr hu s
    norm_num [Range50C4.B,Range50C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1458333/1000000) with hu5|h6
  · apply Range50C5.block_ok hr hu s
    norm_num [Range50C5.B,Range50C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1488333/1000000) with hu6|h7
  · apply Range50C6.block_ok hr hu s
    norm_num [Range50C6.B,Range50C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1528333/1000000) with hu7|h8
  · apply Range50C7.block_ok hr hu s
    norm_num [Range50C7.B,Range50C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1568333/1000000) with hu8|h9
  · apply Range50C8.block_ok hr hu s
    norm_num [Range50C8.B,Range50C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1608333/1000000) with hu9|h10
  · apply Range50C9.block_ok hr hu s
    norm_num [Range50C9.B,Range50C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1658333/1000000) with hu10|h11
  · apply Range50C10.block_ok hr hu s
    norm_num [Range50C10.B,Range50C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1708333/1000000) with hu11|h12
  · apply Range50C11.block_ok hr hu s
    norm_num [Range50C11.B,Range50C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1758333/1000000) with hu12|h13
  · apply Range50C12.block_ok hr hu s
    norm_num [Range50C12.B,Range50C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1808333/1000000) with hu13|h14
  · apply Range50C13.block_ok hr hu s
    norm_num [Range50C13.B,Range50C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1858333/1000000) with hu14|h15
  · apply Range50C14.block_ok hr hu s
    norm_num [Range50C14.B,Range50C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1908333/1000000) with hu15|h16
  · apply Range50C15.block_ok hr hu s
    norm_num [Range50C15.B,Range50C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  rcases le_total (a/b) (1958333/1000000) with hu16|h17
  · apply Range50C16.block_ok hr hu s
    norm_num [Range50C16.B,Range50C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
  have hu17 := s.hi
  · apply Range50C17.block_ok hr hu s
    norm_num [Range50C17.B,Range50C17.F,Span.Has]
    constructor <;> linarith only [h17,hu17]
end AllColours.Bounded
