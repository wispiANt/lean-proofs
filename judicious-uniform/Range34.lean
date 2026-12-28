module

public import Range34Part0
public import Range34Part1
public import Range34Part2
public import Range34Part3
public import Range34Part4
public import Range34Part5
public import Range34Part6
public import Range34Part7
public import Range34Part8
public import Range34Part9
public import Range34Part10
public import Range34Part11
public import Range34Part12
public import Range34Part13
public import Range34Part14
public import Range34Part15
public import Range34Part16
public import Range34Part17

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range34 {r : ℕ} (hr : 34 ≤ r) (hu : r ≤ 34) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range34C0.block_ok hr hu s
    norm_num [Range34C0.B,Range34C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1373333/1000000) with hu1|h2
  · apply Range34C1.block_ok hr hu s
    norm_num [Range34C1.B,Range34C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1393333/1000000) with hu2|h3
  · apply Range34C2.block_ok hr hu s
    norm_num [Range34C2.B,Range34C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1413333/1000000) with hu3|h4
  · apply Range34C3.block_ok hr hu s
    norm_num [Range34C3.B,Range34C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1443333/1000000) with hu4|h5
  · apply Range34C4.block_ok hr hu s
    norm_num [Range34C4.B,Range34C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1473333/1000000) with hu5|h6
  · apply Range34C5.block_ok hr hu s
    norm_num [Range34C5.B,Range34C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1513333/1000000) with hu6|h7
  · apply Range34C6.block_ok hr hu s
    norm_num [Range34C6.B,Range34C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1553333/1000000) with hu7|h8
  · apply Range34C7.block_ok hr hu s
    norm_num [Range34C7.B,Range34C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1593333/1000000) with hu8|h9
  · apply Range34C8.block_ok hr hu s
    norm_num [Range34C8.B,Range34C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1633333/1000000) with hu9|h10
  · apply Range34C9.block_ok hr hu s
    norm_num [Range34C9.B,Range34C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1673333/1000000) with hu10|h11
  · apply Range34C10.block_ok hr hu s
    norm_num [Range34C10.B,Range34C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1723333/1000000) with hu11|h12
  · apply Range34C11.block_ok hr hu s
    norm_num [Range34C11.B,Range34C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1773333/1000000) with hu12|h13
  · apply Range34C12.block_ok hr hu s
    norm_num [Range34C12.B,Range34C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1823333/1000000) with hu13|h14
  · apply Range34C13.block_ok hr hu s
    norm_num [Range34C13.B,Range34C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1873333/1000000) with hu14|h15
  · apply Range34C14.block_ok hr hu s
    norm_num [Range34C14.B,Range34C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1913333/1000000) with hu15|h16
  · apply Range34C15.block_ok hr hu s
    norm_num [Range34C15.B,Range34C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  rcases le_total (a/b) (1953333/1000000) with hu16|h17
  · apply Range34C16.block_ok hr hu s
    norm_num [Range34C16.B,Range34C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
  have hu17 := s.hi
  · apply Range34C17.block_ok hr hu s
    norm_num [Range34C17.B,Range34C17.F,Span.Has]
    constructor <;> linarith only [h17,hu17]
end AllColours.Bounded
