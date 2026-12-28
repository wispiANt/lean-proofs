module

public import Range38Part0
public import Range38Part1
public import Range38Part2
public import Range38Part3
public import Range38Part4
public import Range38Part5
public import Range38Part6
public import Range38Part7
public import Range38Part8

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range38 {r : ℕ} (hr : 38 ≤ r) (hu : r ≤ 38) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range38C0.block_ok hr hu s
    norm_num [Range38C0.B,Range38C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1373333/1000000) with hu1|h2
  · apply Range38C1.block_ok hr hu s
    norm_num [Range38C1.B,Range38C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1403333/1000000) with hu2|h3
  · apply Range38C2.block_ok hr hu s
    norm_num [Range38C2.B,Range38C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1433333/1000000) with hu3|h4
  · apply Range38C3.block_ok hr hu s
    norm_num [Range38C3.B,Range38C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1463333/1000000) with hu4|h5
  · apply Range38C4.block_ok hr hu s
    norm_num [Range38C4.B,Range38C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1503333/1000000) with hu5|h6
  · apply Range38C5.block_ok hr hu s
    norm_num [Range38C5.B,Range38C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1543333/1000000) with hu6|h7
  · apply Range38C6.block_ok hr hu s
    norm_num [Range38C6.B,Range38C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1593333/1000000) with hu7|h8
  · apply Range38C7.block_ok hr hu s
    norm_num [Range38C7.B,Range38C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1643333/1000000) with hu8|h9
  · apply Range38C8.block_ok hr hu s
    norm_num [Range38C8.B,Range38C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1693333/1000000) with hu9|h10
  · apply Range38C9.block_ok hr hu s
    norm_num [Range38C9.B,Range38C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1743333/1000000) with hu10|h11
  · apply Range38C10.block_ok hr hu s
    norm_num [Range38C10.B,Range38C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1793333/1000000) with hu11|h12
  · apply Range38C11.block_ok hr hu s
    norm_num [Range38C11.B,Range38C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1843333/1000000) with hu12|h13
  · apply Range38C12.block_ok hr hu s
    norm_num [Range38C12.B,Range38C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1893333/1000000) with hu13|h14
  · apply Range38C13.block_ok hr hu s
    norm_num [Range38C13.B,Range38C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1943333/1000000) with hu14|h15
  · apply Range38C14.block_ok hr hu s
    norm_num [Range38C14.B,Range38C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1993333/1000000) with hu15|h16
  · apply Range38C15.block_ok hr hu s
    norm_num [Range38C15.B,Range38C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  have hu16 := s.hi
  · apply Range38C16.block_ok hr hu s
    norm_num [Range38C16.B,Range38C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
end AllColours.Bounded
