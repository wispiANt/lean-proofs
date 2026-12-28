module

public import Range46Part0
public import Range46Part1
public import Range46Part2
public import Range46Part3
public import Range46Part4

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range46 {r : ℕ} (hr : 46 ≤ r) (hu : r ≤ 47) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range46C0.block_ok hr hu s
    norm_num [Range46C0.B,Range46C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1373333/1000000) with hu1|h2
  · apply Range46C1.block_ok hr hu s
    norm_num [Range46C1.B,Range46C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1393333/1000000) with hu2|h3
  · apply Range46C2.block_ok hr hu s
    norm_num [Range46C2.B,Range46C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1423333/1000000) with hu3|h4
  · apply Range46C3.block_ok hr hu s
    norm_num [Range46C3.B,Range46C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1453333/1000000) with hu4|h5
  · apply Range46C4.block_ok hr hu s
    norm_num [Range46C4.B,Range46C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1483333/1000000) with hu5|h6
  · apply Range46C5.block_ok hr hu s
    norm_num [Range46C5.B,Range46C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1523333/1000000) with hu6|h7
  · apply Range46C6.block_ok hr hu s
    norm_num [Range46C6.B,Range46C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1563333/1000000) with hu7|h8
  · apply Range46C7.block_ok hr hu s
    norm_num [Range46C7.B,Range46C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1613333/1000000) with hu8|h9
  · apply Range46C8.block_ok hr hu s
    norm_num [Range46C8.B,Range46C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1663333/1000000) with hu9|h10
  · apply Range46C9.block_ok hr hu s
    norm_num [Range46C9.B,Range46C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1713333/1000000) with hu10|h11
  · apply Range46C10.block_ok hr hu s
    norm_num [Range46C10.B,Range46C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1763333/1000000) with hu11|h12
  · apply Range46C11.block_ok hr hu s
    norm_num [Range46C11.B,Range46C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1813333/1000000) with hu12|h13
  · apply Range46C12.block_ok hr hu s
    norm_num [Range46C12.B,Range46C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1873333/1000000) with hu13|h14
  · apply Range46C13.block_ok hr hu s
    norm_num [Range46C13.B,Range46C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1923333/1000000) with hu14|h15
  · apply Range46C14.block_ok hr hu s
    norm_num [Range46C14.B,Range46C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1973333/1000000) with hu15|h16
  · apply Range46C15.block_ok hr hu s
    norm_num [Range46C15.B,Range46C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  have hu16 := s.hi
  · apply Range46C16.block_ok hr hu s
    norm_num [Range46C16.B,Range46C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
end AllColours.Bounded
