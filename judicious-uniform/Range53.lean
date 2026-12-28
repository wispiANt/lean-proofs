module

public import Range53Part0
public import Range53Part1
public import Range53Part2
public import Range53Part3

@[expose] public section

open TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded
theorem range53 {r : ℕ} (hr : 53 ≤ r) (hu : r ≤ 55) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  have h0 := s.lo
  rcases le_total (a/b) (1353333/1000000) with hu0|h1
  · apply Range53C0.block_ok hr hu s
    norm_num [Range53C0.B,Range53C0.F,Span.Has]
    constructor <;> linarith only [h0,hu0]
  rcases le_total (a/b) (1383333/1000000) with hu1|h2
  · apply Range53C1.block_ok hr hu s
    norm_num [Range53C1.B,Range53C1.F,Span.Has]
    constructor <;> linarith only [h1,hu1]
  rcases le_total (a/b) (1413333/1000000) with hu2|h3
  · apply Range53C2.block_ok hr hu s
    norm_num [Range53C2.B,Range53C2.F,Span.Has]
    constructor <;> linarith only [h2,hu2]
  rcases le_total (a/b) (1453333/1000000) with hu3|h4
  · apply Range53C3.block_ok hr hu s
    norm_num [Range53C3.B,Range53C3.F,Span.Has]
    constructor <;> linarith only [h3,hu3]
  rcases le_total (a/b) (1493333/1000000) with hu4|h5
  · apply Range53C4.block_ok hr hu s
    norm_num [Range53C4.B,Range53C4.F,Span.Has]
    constructor <;> linarith only [h4,hu4]
  rcases le_total (a/b) (1543333/1000000) with hu5|h6
  · apply Range53C5.block_ok hr hu s
    norm_num [Range53C5.B,Range53C5.F,Span.Has]
    constructor <;> linarith only [h5,hu5]
  rcases le_total (a/b) (1593333/1000000) with hu6|h7
  · apply Range53C6.block_ok hr hu s
    norm_num [Range53C6.B,Range53C6.F,Span.Has]
    constructor <;> linarith only [h6,hu6]
  rcases le_total (a/b) (1653333/1000000) with hu7|h8
  · apply Range53C7.block_ok hr hu s
    norm_num [Range53C7.B,Range53C7.F,Span.Has]
    constructor <;> linarith only [h7,hu7]
  rcases le_total (a/b) (1713333/1000000) with hu8|h9
  · apply Range53C8.block_ok hr hu s
    norm_num [Range53C8.B,Range53C8.F,Span.Has]
    constructor <;> linarith only [h8,hu8]
  rcases le_total (a/b) (1773333/1000000) with hu9|h10
  · apply Range53C9.block_ok hr hu s
    norm_num [Range53C9.B,Range53C9.F,Span.Has]
    constructor <;> linarith only [h9,hu9]
  rcases le_total (a/b) (1833333/1000000) with hu10|h11
  · apply Range53C10.block_ok hr hu s
    norm_num [Range53C10.B,Range53C10.F,Span.Has]
    constructor <;> linarith only [h10,hu10]
  rcases le_total (a/b) (1893333/1000000) with hu11|h12
  · apply Range53C11.block_ok hr hu s
    norm_num [Range53C11.B,Range53C11.F,Span.Has]
    constructor <;> linarith only [h11,hu11]
  rcases le_total (a/b) (1953333/1000000) with hu12|h13
  · apply Range53C12.block_ok hr hu s
    norm_num [Range53C12.B,Range53C12.F,Span.Has]
    constructor <;> linarith only [h12,hu12]
  have hu13 := s.hi
  · apply Range53C13.block_ok hr hu s
    norm_num [Range53C13.B,Range53C13.F,Span.Has]
    constructor <;> linarith only [h13,hu13]
end AllColours.Bounded
