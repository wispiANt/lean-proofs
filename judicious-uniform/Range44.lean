module

public import Range44Part0
public import Range44Part1
public import Range44Part2
public import Range44Part3
public import Range44Part4

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range44 {r : ℕ} (hr : 44 ≤ r) (hu : r ≤ 45) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1348333/1000000) with hu0|h1
  · apply Range44C0.block_ok hr hu s
    norm_num [Range44C0.B,Range44C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1368333/1000000) with hu1|h2
  · apply Range44C1.block_ok hr hu s
    norm_num [Range44C1.B,Range44C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1388333/1000000) with hu2|h3
  · apply Range44C2.block_ok hr hu s
    norm_num [Range44C2.B,Range44C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1408333/1000000) with hu3|h4
  · apply Range44C3.block_ok hr hu s
    norm_num [Range44C3.B,Range44C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1428333/1000000) with hu4|h5
  · apply Range44C4.block_ok hr hu s
    norm_num [Range44C4.B,Range44C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1458333/1000000) with hu5|h6
  · apply Range44C5.block_ok hr hu s
    norm_num [Range44C5.B,Range44C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1488333/1000000) with hu6|h7
  · apply Range44C6.block_ok hr hu s
    norm_num [Range44C6.B,Range44C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1528333/1000000) with hu7|h8
  · apply Range44C7.block_ok hr hu s
    norm_num [Range44C7.B,Range44C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1568333/1000000) with hu8|h9
  · apply Range44C8.block_ok hr hu s
    norm_num [Range44C8.B,Range44C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1608333/1000000) with hu9|h10
  · apply Range44C9.block_ok hr hu s
    norm_num [Range44C9.B,Range44C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1648333/1000000) with hu10|h11
  · apply Range44C10.block_ok hr hu s
    norm_num [Range44C10.B,Range44C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1698333/1000000) with hu11|h12
  · apply Range44C11.block_ok hr hu s
    norm_num [Range44C11.B,Range44C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1748333/1000000) with hu12|h13
  · apply Range44C12.block_ok hr hu s
    norm_num [Range44C12.B,Range44C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1798333/1000000) with hu13|h14
  · apply Range44C13.block_ok hr hu s
    norm_num [Range44C13.B,Range44C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1848333/1000000) with hu14|h15
  · apply Range44C14.block_ok hr hu s
    norm_num [Range44C14.B,Range44C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1898333/1000000) with hu15|h16
  · apply Range44C15.block_ok hr hu s
    norm_num [Range44C15.B,Range44C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  rcases le_total (a/b) (1948333/1000000) with hu16|h17
  · apply Range44C16.block_ok hr hu s
    norm_num [Range44C16.B,Range44C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
  rcases le_total (a/b) (1988333/1000000) with hu17|h18
  · apply Range44C17.block_ok hr hu s
    norm_num [Range44C17.B,Range44C17.F,Span.Has]
    constructor <;> linarith only [h17,hu17]
  have hu18 := s.hi
  · apply Range44C18.block_ok hr hu s
    norm_num [Range44C18.B,Range44C18.F,Span.Has]
    constructor <;> linarith only [h18,hu18]
end AllColours.Bounded
