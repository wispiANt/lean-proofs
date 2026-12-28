module

public import Range41Part0
public import Range41Part1
public import Range41Part2
public import Range41Part3

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range41 {r : ℕ} (hr : 41 ≤ r) (hu : r ≤ 41) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range41C0.block_ok hr hu s
    norm_num [Range41C0.B,Range41C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1383333/1000000) with hu1|h2
  · apply Range41C1.block_ok hr hu s
    norm_num [Range41C1.B,Range41C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1413333/1000000) with hu2|h3
  · apply Range41C2.block_ok hr hu s
    norm_num [Range41C2.B,Range41C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1443333/1000000) with hu3|h4
  · apply Range41C3.block_ok hr hu s
    norm_num [Range41C3.B,Range41C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1483333/1000000) with hu4|h5
  · apply Range41C4.block_ok hr hu s
    norm_num [Range41C4.B,Range41C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1533333/1000000) with hu5|h6
  · apply Range41C5.block_ok hr hu s
    norm_num [Range41C5.B,Range41C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1583333/1000000) with hu6|h7
  · apply Range41C6.block_ok hr hu s
    norm_num [Range41C6.B,Range41C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1633333/1000000) with hu7|h8
  · apply Range41C7.block_ok hr hu s
    norm_num [Range41C7.B,Range41C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1693333/1000000) with hu8|h9
  · apply Range41C8.block_ok hr hu s
    norm_num [Range41C8.B,Range41C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1753333/1000000) with hu9|h10
  · apply Range41C9.block_ok hr hu s
    norm_num [Range41C9.B,Range41C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1813333/1000000) with hu10|h11
  · apply Range41C10.block_ok hr hu s
    norm_num [Range41C10.B,Range41C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1873333/1000000) with hu11|h12
  · apply Range41C11.block_ok hr hu s
    norm_num [Range41C11.B,Range41C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1933333/1000000) with hu12|h13
  · apply Range41C12.block_ok hr hu s
    norm_num [Range41C12.B,Range41C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1993333/1000000) with hu13|h14
  · apply Range41C13.block_ok hr hu s
    norm_num [Range41C13.B,Range41C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  have hu14 := s.hi
  · apply Range41C14.block_ok hr hu s
    norm_num [Range41C14.B,Range41C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
end AllColours.Bounded
