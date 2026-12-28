module

public import Range67Part0
public import Range67Part1
public import Range67Part2

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range67 {r : ℕ} (hr : 67 ≤ r) (hu : r ≤ 71) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1363333/1000000) with hu0|h1
  · apply Range67C0.block_ok hr hu s
    norm_num [Range67C0.B,Range67C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1393333/1000000) with hu1|h2
  · apply Range67C1.block_ok hr hu s
    norm_num [Range67C1.B,Range67C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1433333/1000000) with hu2|h3
  · apply Range67C2.block_ok hr hu s
    norm_num [Range67C2.B,Range67C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1483333/1000000) with hu3|h4
  · apply Range67C3.block_ok hr hu s
    norm_num [Range67C3.B,Range67C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1533333/1000000) with hu4|h5
  · apply Range67C4.block_ok hr hu s
    norm_num [Range67C4.B,Range67C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1593333/1000000) with hu5|h6
  · apply Range67C5.block_ok hr hu s
    norm_num [Range67C5.B,Range67C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1653333/1000000) with hu6|h7
  · apply Range67C6.block_ok hr hu s
    norm_num [Range67C6.B,Range67C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1713333/1000000) with hu7|h8
  · apply Range67C7.block_ok hr hu s
    norm_num [Range67C7.B,Range67C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1793333/1000000) with hu8|h9
  · apply Range67C8.block_ok hr hu s
    norm_num [Range67C8.B,Range67C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1873333/1000000) with hu9|h10
  · apply Range67C9.block_ok hr hu s
    norm_num [Range67C9.B,Range67C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1953333/1000000) with hu10|h11
  · apply Range67C10.block_ok hr hu s
    norm_num [Range67C10.B,Range67C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  have hu11 := s.hi
  · apply Range67C11.block_ok hr hu s
    norm_num [Range67C11.B,Range67C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
end AllColours.Bounded
