module

public import Range72Part0
public import Range72Part1
public import Range72Part2

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range72 {r : ℕ} (hr : 72 ≤ r) (hu : r ≤ 77) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range72C0.block_ok hr hu s
    norm_num [Range72C0.B,Range72C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1383333/1000000) with hu1|h2
  · apply Range72C1.block_ok hr hu s
    norm_num [Range72C1.B,Range72C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1423333/1000000) with hu2|h3
  · apply Range72C2.block_ok hr hu s
    norm_num [Range72C2.B,Range72C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1473333/1000000) with hu3|h4
  · apply Range72C3.block_ok hr hu s
    norm_num [Range72C3.B,Range72C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1523333/1000000) with hu4|h5
  · apply Range72C4.block_ok hr hu s
    norm_num [Range72C4.B,Range72C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1583333/1000000) with hu5|h6
  · apply Range72C5.block_ok hr hu s
    norm_num [Range72C5.B,Range72C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1643333/1000000) with hu6|h7
  · apply Range72C6.block_ok hr hu s
    norm_num [Range72C6.B,Range72C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1703333/1000000) with hu7|h8
  · apply Range72C7.block_ok hr hu s
    norm_num [Range72C7.B,Range72C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1783333/1000000) with hu8|h9
  · apply Range72C8.block_ok hr hu s
    norm_num [Range72C8.B,Range72C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1863333/1000000) with hu9|h10
  · apply Range72C9.block_ok hr hu s
    norm_num [Range72C9.B,Range72C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1943333/1000000) with hu10|h11
  · apply Range72C10.block_ok hr hu s
    norm_num [Range72C10.B,Range72C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  have hu11 := s.hi
  · apply Range72C11.block_ok hr hu s
    norm_num [Range72C11.B,Range72C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
end AllColours.Bounded
