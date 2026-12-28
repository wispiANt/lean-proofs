module

public import Range40Part0
public import Range40Part1
public import Range40Part2
public import Range40Part3
public import Range40Part4
public import Range40Part5
public import Range40Part6
public import Range40Part7

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range40 {r : ℕ} (hr : 40 ≤ r) (hu : r ≤ 40) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range40C0.block_ok hr hu s
    norm_num [Range40C0.B,Range40C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1383333/1000000) with hu1|h2
  · apply Range40C1.block_ok hr hu s
    norm_num [Range40C1.B,Range40C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1413333/1000000) with hu2|h3
  · apply Range40C2.block_ok hr hu s
    norm_num [Range40C2.B,Range40C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1443333/1000000) with hu3|h4
  · apply Range40C3.block_ok hr hu s
    norm_num [Range40C3.B,Range40C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1483333/1000000) with hu4|h5
  · apply Range40C4.block_ok hr hu s
    norm_num [Range40C4.B,Range40C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1523333/1000000) with hu5|h6
  · apply Range40C5.block_ok hr hu s
    norm_num [Range40C5.B,Range40C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1573333/1000000) with hu6|h7
  · apply Range40C6.block_ok hr hu s
    norm_num [Range40C6.B,Range40C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1623333/1000000) with hu7|h8
  · apply Range40C7.block_ok hr hu s
    norm_num [Range40C7.B,Range40C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1673333/1000000) with hu8|h9
  · apply Range40C8.block_ok hr hu s
    norm_num [Range40C8.B,Range40C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1723333/1000000) with hu9|h10
  · apply Range40C9.block_ok hr hu s
    norm_num [Range40C9.B,Range40C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1783333/1000000) with hu10|h11
  · apply Range40C10.block_ok hr hu s
    norm_num [Range40C10.B,Range40C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1843333/1000000) with hu11|h12
  · apply Range40C11.block_ok hr hu s
    norm_num [Range40C11.B,Range40C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1903333/1000000) with hu12|h13
  · apply Range40C12.block_ok hr hu s
    norm_num [Range40C12.B,Range40C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1953333/1000000) with hu13|h14
  · apply Range40C13.block_ok hr hu s
    norm_num [Range40C13.B,Range40C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  have hu14 := s.hi
  · apply Range40C14.block_ok hr hu s
    norm_num [Range40C14.B,Range40C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
end AllColours.Bounded
