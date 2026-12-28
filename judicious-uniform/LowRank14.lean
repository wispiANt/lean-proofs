module

public import Sparse
public import LowR14B0Check
public import LowR14B1Check
public import LowR14B2Check
public import LowR14B3Check
public import LowR14B4Check
public import LowR14B5Check
public import LowR14B6Check
public import LowR14B7Check
public import LowR14B8Check
public import LowR14B9Check
public import LowR14B10Check
public import LowR14B11Check
public import LowR14B12Check
public import LowR14B13Check
public import LowR14B14Check
public import LowR14B15Check
public import LowR14B16Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_14 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 14 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13413333333/10000000000) with u0|h1
    · apply LowR14B0.block_ok s
      norm_num [LowR14B0.B,LowR14B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13503333333/10000000000) with u1|h2
    · apply LowR14B1.block_ok s
      norm_num [LowR14B1.B,LowR14B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13603333333/10000000000) with u2|h3
    · apply LowR14B2.block_ok s
      norm_num [LowR14B2.B,LowR14B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13713333333/10000000000) with u3|h4
    · apply LowR14B3.block_ok s
      norm_num [LowR14B3.B,LowR14B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13833333333/10000000000) with u4|h5
    · apply LowR14B4.block_ok s
      norm_num [LowR14B4.B,LowR14B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13953333333/10000000000) with u5|h6
    · apply LowR14B5.block_ok s
      norm_num [LowR14B5.B,LowR14B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14083333333/10000000000) with u6|h7
    · apply LowR14B6.block_ok s
      norm_num [LowR14B6.B,LowR14B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14223333333/10000000000) with u7|h8
    · apply LowR14B7.block_ok s
      norm_num [LowR14B7.B,LowR14B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14373333333/10000000000) with u8|h9
    · apply LowR14B8.block_ok s
      norm_num [LowR14B8.B,LowR14B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14533333333/10000000000) with u9|h10
    · apply LowR14B9.block_ok s
      norm_num [LowR14B9.B,LowR14B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14703333333/10000000000) with u10|h11
    · apply LowR14B10.block_ok s
      norm_num [LowR14B10.B,LowR14B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14883333333/10000000000) with u11|h12
    · apply LowR14B11.block_ok s
      norm_num [LowR14B11.B,LowR14B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    have u12 := h
    · apply LowR14B12.block_ok s
      norm_num [LowR14B12.B,LowR14B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
  · apply LowR14B13.block_ok s
    norm_num [h,LowR14B13.B,LowR14B13.F,Span.Has]
  · apply LowR14B14.block_ok s
    norm_num [h,LowR14B14.B,LowR14B14.F,Span.Has]
  · apply LowR14B15.block_ok s
    norm_num [h,LowR14B15.B,LowR14B15.F,Span.Has]
  · apply LowR14B16.block_ok s
    norm_num [h,LowR14B16.B,LowR14B16.F,Span.Has]
end AllColours.Bounded
