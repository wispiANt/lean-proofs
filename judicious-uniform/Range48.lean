module

public import Range48Part0
public import Range48Part1
public import Range48Part2
public import Range48Part3

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range48 {r : ℕ} (hr : 48 ≤ r) (hu : r ≤ 49) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range48C0.block_ok hr hu s
    norm_num [Range48C0.B,Range48C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1383333/1000000) with hu1|h2
  · apply Range48C1.block_ok hr hu s
    norm_num [Range48C1.B,Range48C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1413333/1000000) with hu2|h3
  · apply Range48C2.block_ok hr hu s
    norm_num [Range48C2.B,Range48C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1453333/1000000) with hu3|h4
  · apply Range48C3.block_ok hr hu s
    norm_num [Range48C3.B,Range48C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1493333/1000000) with hu4|h5
  · apply Range48C4.block_ok hr hu s
    norm_num [Range48C4.B,Range48C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1543333/1000000) with hu5|h6
  · apply Range48C5.block_ok hr hu s
    norm_num [Range48C5.B,Range48C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1593333/1000000) with hu6|h7
  · apply Range48C6.block_ok hr hu s
    norm_num [Range48C6.B,Range48C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1653333/1000000) with hu7|h8
  · apply Range48C7.block_ok hr hu s
    norm_num [Range48C7.B,Range48C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1713333/1000000) with hu8|h9
  · apply Range48C8.block_ok hr hu s
    norm_num [Range48C8.B,Range48C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1773333/1000000) with hu9|h10
  · apply Range48C9.block_ok hr hu s
    norm_num [Range48C9.B,Range48C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1833333/1000000) with hu10|h11
  · apply Range48C10.block_ok hr hu s
    norm_num [Range48C10.B,Range48C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1893333/1000000) with hu11|h12
  · apply Range48C11.block_ok hr hu s
    norm_num [Range48C11.B,Range48C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1953333/1000000) with hu12|h13
  · apply Range48C12.block_ok hr hu s
    norm_num [Range48C12.B,Range48C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  have hu13 := s.hi
  · apply Range48C13.block_ok hr hu s
    norm_num [Range48C13.B,Range48C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
end AllColours.Bounded
