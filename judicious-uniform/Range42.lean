module

public import Range42Part0
public import Range42Part1
public import Range42Part2
public import Range42Part3
public import Range42Part4
public import Range42Part5

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range42 {r : ℕ} (hr : 42 ≤ r) (hu : r ≤ 43) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1343333/1000000) with hu0|h1
  · apply Range42C0.block_ok hr hu s
    norm_num [Range42C0.B,Range42C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1358333/1000000) with hu1|h2
  · apply Range42C1.block_ok hr hu s
    norm_num [Range42C1.B,Range42C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1373333/1000000) with hu2|h3
  · apply Range42C2.block_ok hr hu s
    norm_num [Range42C2.B,Range42C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1388333/1000000) with hu3|h4
  · apply Range42C3.block_ok hr hu s
    norm_num [Range42C3.B,Range42C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1408333/1000000) with hu4|h5
  · apply Range42C4.block_ok hr hu s
    norm_num [Range42C4.B,Range42C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1428333/1000000) with hu5|h6
  · apply Range42C5.block_ok hr hu s
    norm_num [Range42C5.B,Range42C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1448333/1000000) with hu6|h7
  · apply Range42C6.block_ok hr hu s
    norm_num [Range42C6.B,Range42C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1468333/1000000) with hu7|h8
  · apply Range42C7.block_ok hr hu s
    norm_num [Range42C7.B,Range42C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1498333/1000000) with hu8|h9
  · apply Range42C8.block_ok hr hu s
    norm_num [Range42C8.B,Range42C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1528333/1000000) with hu9|h10
  · apply Range42C9.block_ok hr hu s
    norm_num [Range42C9.B,Range42C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1558333/1000000) with hu10|h11
  · apply Range42C10.block_ok hr hu s
    norm_num [Range42C10.B,Range42C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1598333/1000000) with hu11|h12
  · apply Range42C11.block_ok hr hu s
    norm_num [Range42C11.B,Range42C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1638333/1000000) with hu12|h13
  · apply Range42C12.block_ok hr hu s
    norm_num [Range42C12.B,Range42C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  rcases le_total (a/b) (1678333/1000000) with hu13|h14
  · apply Range42C13.block_ok hr hu s
    norm_num [Range42C13.B,Range42C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
  rcases le_total (a/b) (1718333/1000000) with hu14|h15
  · apply Range42C14.block_ok hr hu s
    norm_num [Range42C14.B,Range42C14.F,Span.Has]
    constructor <;> linarith only [h14,hu14]
  rcases le_total (a/b) (1758333/1000000) with hu15|h16
  · apply Range42C15.block_ok hr hu s
    norm_num [Range42C15.B,Range42C15.F,Span.Has]
    constructor <;> linarith only [h15,hu15]
  rcases le_total (a/b) (1798333/1000000) with hu16|h17
  · apply Range42C16.block_ok hr hu s
    norm_num [Range42C16.B,Range42C16.F,Span.Has]
    constructor <;> linarith only [h16,hu16]
  rcases le_total (a/b) (1838333/1000000) with hu17|h18
  · apply Range42C17.block_ok hr hu s
    norm_num [Range42C17.B,Range42C17.F,Span.Has]
    constructor <;> linarith only [h17,hu17]
  rcases le_total (a/b) (1878333/1000000) with hu18|h19
  · apply Range42C18.block_ok hr hu s
    norm_num [Range42C18.B,Range42C18.F,Span.Has]
    constructor <;> linarith only [h18,hu18]
  rcases le_total (a/b) (1918333/1000000) with hu19|h20
  · apply Range42C19.block_ok hr hu s
    norm_num [Range42C19.B,Range42C19.F,Span.Has]
    constructor <;> linarith only [h19,hu19]
  rcases le_total (a/b) (1958333/1000000) with hu20|h21
  · apply Range42C20.block_ok hr hu s
    norm_num [Range42C20.B,Range42C20.F,Span.Has]
    constructor <;> linarith only [h20,hu20]
  have hu21 := s.hi
  · apply Range42C21.block_ok hr hu s
    norm_num [Range42C21.B,Range42C21.F,Span.Has]
    constructor <;> linarith only [h21,hu21]
end AllColours.Bounded
