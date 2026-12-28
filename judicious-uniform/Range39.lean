module

public import Range39Part0
public import Range39Part1
public import Range39Part2
public import Range39Part3
public import Range39Part4
public import Range39Part5
public import Range39Part6
public import Range39Part7

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range39 {r : ℕ} (hr : 39 ≤ r) (hu : r ≤ 39) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range39C0.block_ok hr hu s
    norm_num [Range39C0.B,Range39C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1373333/1000000) with hu1|h2
  · apply Range39C1.block_ok hr hu s
    norm_num [Range39C1.B,Range39C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1403333/1000000) with hu2|h3
  · apply Range39C2.block_ok hr hu s
    norm_num [Range39C2.B,Range39C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1433333/1000000) with hu3|h4
  · apply Range39C3.block_ok hr hu s
    norm_num [Range39C3.B,Range39C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1463333/1000000) with hu4|h5
  · apply Range39C4.block_ok hr hu s
    norm_num [Range39C4.B,Range39C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1503333/1000000) with hu5|h6
  · apply Range39C5.block_ok hr hu s
    norm_num [Range39C5.B,Range39C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1553333/1000000) with hu6|h7
  · apply Range39C6.block_ok hr hu s
    norm_num [Range39C6.B,Range39C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1603333/1000000) with hu7|h8
  · apply Range39C7.block_ok hr hu s
    norm_num [Range39C7.B,Range39C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1653333/1000000) with hu8|h9
  · apply Range39C8.block_ok hr hu s
    norm_num [Range39C8.B,Range39C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1703333/1000000) with hu9|h10
  · apply Range39C9.block_ok hr hu s
    norm_num [Range39C9.B,Range39C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1763333/1000000) with hu10|h11
  · apply Range39C10.block_ok hr hu s
    norm_num [Range39C10.B,Range39C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1823333/1000000) with hu11|h12
  · apply Range39C11.block_ok hr hu s
    norm_num [Range39C11.B,Range39C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1883333/1000000) with hu12|h13
  · apply Range39C12.block_ok hr hu s
    norm_num [Range39C12.B,Range39C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1933333/1000000) with hu13|h14
  · apply Range39C13.block_ok hr hu s
    norm_num [Range39C13.B,Range39C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1983333/1000000) with hu14|h15
  · apply Range39C14.block_ok hr hu s
    norm_num [Range39C14.B,Range39C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  have hu15 := s.hi
  · apply Range39C15.block_ok hr hu s
    norm_num [Range39C15.B,Range39C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
end AllColours.Bounded
