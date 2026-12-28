module

public import Range59Part0
public import Range59Part1
public import Range59Part2
public import Range59Part3

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range59 {r : ℕ} (hr : 59 ≤ r) (hu : r ≤ 62) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range59C0.block_ok hr hu s
    norm_num [Range59C0.B,Range59C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1383333/1000000) with hu1|h2
  · apply Range59C1.block_ok hr hu s
    norm_num [Range59C1.B,Range59C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1423333/1000000) with hu2|h3
  · apply Range59C2.block_ok hr hu s
    norm_num [Range59C2.B,Range59C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1463333/1000000) with hu3|h4
  · apply Range59C3.block_ok hr hu s
    norm_num [Range59C3.B,Range59C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1503333/1000000) with hu4|h5
  · apply Range59C4.block_ok hr hu s
    norm_num [Range59C4.B,Range59C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1553333/1000000) with hu5|h6
  · apply Range59C5.block_ok hr hu s
    norm_num [Range59C5.B,Range59C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1613333/1000000) with hu6|h7
  · apply Range59C6.block_ok hr hu s
    norm_num [Range59C6.B,Range59C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1673333/1000000) with hu7|h8
  · apply Range59C7.block_ok hr hu s
    norm_num [Range59C7.B,Range59C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1733333/1000000) with hu8|h9
  · apply Range59C8.block_ok hr hu s
    norm_num [Range59C8.B,Range59C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1793333/1000000) with hu9|h10
  · apply Range59C9.block_ok hr hu s
    norm_num [Range59C9.B,Range59C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1873333/1000000) with hu10|h11
  · apply Range59C10.block_ok hr hu s
    norm_num [Range59C10.B,Range59C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1953333/1000000) with hu11|h12
  · apply Range59C11.block_ok hr hu s
    norm_num [Range59C11.B,Range59C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  have hu12 := s.hi
  · apply Range59C12.block_ok hr hu s
    norm_num [Range59C12.B,Range59C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
end AllColours.Bounded
