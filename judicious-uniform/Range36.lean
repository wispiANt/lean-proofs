module

public import Range36Part0
public import Range36Part1
public import Range36Part2
public import Range36Part3
public import Range36Part4
public import Range36Part5
public import Range36Part6
public import Range36Part7
public import Range36Part8

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range36 {r : ℕ} (hr : 36 ≤ r) (hu : r ≤ 36) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range36C0.block_ok hr hu s
    norm_num [Range36C0.B,Range36C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1373333/1000000) with hu1|h2
  · apply Range36C1.block_ok hr hu s
    norm_num [Range36C1.B,Range36C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1393333/1000000) with hu2|h3
  · apply Range36C2.block_ok hr hu s
    norm_num [Range36C2.B,Range36C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1423333/1000000) with hu3|h4
  · apply Range36C3.block_ok hr hu s
    norm_num [Range36C3.B,Range36C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1453333/1000000) with hu4|h5
  · apply Range36C4.block_ok hr hu s
    norm_num [Range36C4.B,Range36C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1483333/1000000) with hu5|h6
  · apply Range36C5.block_ok hr hu s
    norm_num [Range36C5.B,Range36C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1523333/1000000) with hu6|h7
  · apply Range36C6.block_ok hr hu s
    norm_num [Range36C6.B,Range36C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1563333/1000000) with hu7|h8
  · apply Range36C7.block_ok hr hu s
    norm_num [Range36C7.B,Range36C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1613333/1000000) with hu8|h9
  · apply Range36C8.block_ok hr hu s
    norm_num [Range36C8.B,Range36C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1663333/1000000) with hu9|h10
  · apply Range36C9.block_ok hr hu s
    norm_num [Range36C9.B,Range36C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1713333/1000000) with hu10|h11
  · apply Range36C10.block_ok hr hu s
    norm_num [Range36C10.B,Range36C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1763333/1000000) with hu11|h12
  · apply Range36C11.block_ok hr hu s
    norm_num [Range36C11.B,Range36C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1813333/1000000) with hu12|h13
  · apply Range36C12.block_ok hr hu s
    norm_num [Range36C12.B,Range36C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1863333/1000000) with hu13|h14
  · apply Range36C13.block_ok hr hu s
    norm_num [Range36C13.B,Range36C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1913333/1000000) with hu14|h15
  · apply Range36C14.block_ok hr hu s
    norm_num [Range36C14.B,Range36C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1963333/1000000) with hu15|h16
  · apply Range36C15.block_ok hr hu s
    norm_num [Range36C15.B,Range36C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  have hu16 := s.hi
  · apply Range36C16.block_ok hr hu s
    norm_num [Range36C16.B,Range36C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
end AllColours.Bounded
