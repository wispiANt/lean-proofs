module

public import Range35Part0
public import Range35Part1
public import Range35Part2
public import Range35Part3
public import Range35Part4
public import Range35Part5
public import Range35Part6
public import Range35Part7
public import Range35Part8
public import Range35Part9
public import Range35Part10
public import Range35Part11
public import Range35Part12
public import Range35Part13
public import Range35Part14
public import Range35Part15
public import Range35Part16

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range35 {r : ℕ} (hr : 35 ≤ r) (hu : r ≤ 35) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range35C0.block_ok hr hu s
    norm_num [Range35C0.B,Range35C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1373333/1000000) with hu1|h2
  · apply Range35C1.block_ok hr hu s
    norm_num [Range35C1.B,Range35C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1393333/1000000) with hu2|h3
  · apply Range35C2.block_ok hr hu s
    norm_num [Range35C2.B,Range35C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1423333/1000000) with hu3|h4
  · apply Range35C3.block_ok hr hu s
    norm_num [Range35C3.B,Range35C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1453333/1000000) with hu4|h5
  · apply Range35C4.block_ok hr hu s
    norm_num [Range35C4.B,Range35C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1483333/1000000) with hu5|h6
  · apply Range35C5.block_ok hr hu s
    norm_num [Range35C5.B,Range35C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1523333/1000000) with hu6|h7
  · apply Range35C6.block_ok hr hu s
    norm_num [Range35C6.B,Range35C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1563333/1000000) with hu7|h8
  · apply Range35C7.block_ok hr hu s
    norm_num [Range35C7.B,Range35C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1603333/1000000) with hu8|h9
  · apply Range35C8.block_ok hr hu s
    norm_num [Range35C8.B,Range35C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1653333/1000000) with hu9|h10
  · apply Range35C9.block_ok hr hu s
    norm_num [Range35C9.B,Range35C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1703333/1000000) with hu10|h11
  · apply Range35C10.block_ok hr hu s
    norm_num [Range35C10.B,Range35C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1753333/1000000) with hu11|h12
  · apply Range35C11.block_ok hr hu s
    norm_num [Range35C11.B,Range35C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1803333/1000000) with hu12|h13
  · apply Range35C12.block_ok hr hu s
    norm_num [Range35C12.B,Range35C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1853333/1000000) with hu13|h14
  · apply Range35C13.block_ok hr hu s
    norm_num [Range35C13.B,Range35C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1903333/1000000) with hu14|h15
  · apply Range35C14.block_ok hr hu s
    norm_num [Range35C14.B,Range35C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1953333/1000000) with hu15|h16
  · apply Range35C15.block_ok hr hu s
    norm_num [Range35C15.B,Range35C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  have hu16 := s.hi
  · apply Range35C16.block_ok hr hu s
    norm_num [Range35C16.B,Range35C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
end AllColours.Bounded
