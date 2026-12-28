module

public import Sparse
public import LowR15B0Check
public import LowR15B1Check
public import LowR15B2Check
public import LowR15B3Check
public import LowR15B4Check
public import LowR15B5Check
public import LowR15B6Check
public import LowR15B7Check
public import LowR15B8Check
public import LowR15B9Check
public import LowR15B10Check
public import LowR15B11Check
public import LowR15B12Check
public import LowR15B13Check
public import LowR15B14Check
public import LowR15B15Check
public import LowR15B16Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_15 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 15 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13423333333/10000000000) with u0|h1
    · apply LowR15B0.block_ok s
      norm_num [LowR15B0.B,LowR15B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13513333333/10000000000) with u1|h2
    · apply LowR15B1.block_ok s
      norm_num [LowR15B1.B,LowR15B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13613333333/10000000000) with u2|h3
    · apply LowR15B2.block_ok s
      norm_num [LowR15B2.B,LowR15B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13723333333/10000000000) with u3|h4
    · apply LowR15B3.block_ok s
      norm_num [LowR15B3.B,LowR15B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13843333333/10000000000) with u4|h5
    · apply LowR15B4.block_ok s
      norm_num [LowR15B4.B,LowR15B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13973333333/10000000000) with u5|h6
    · apply LowR15B5.block_ok s
      norm_num [LowR15B5.B,LowR15B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14113333333/10000000000) with u6|h7
    · apply LowR15B6.block_ok s
      norm_num [LowR15B6.B,LowR15B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14263333333/10000000000) with u7|h8
    · apply LowR15B7.block_ok s
      norm_num [LowR15B7.B,LowR15B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14423333333/10000000000) with u8|h9
    · apply LowR15B8.block_ok s
      norm_num [LowR15B8.B,LowR15B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14593333333/10000000000) with u9|h10
    · apply LowR15B9.block_ok s
      norm_num [LowR15B9.B,LowR15B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14773333333/10000000000) with u10|h11
    · apply LowR15B10.block_ok s
      norm_num [LowR15B10.B,LowR15B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14963333333/10000000000) with u11|h12
    · apply LowR15B11.block_ok s
      norm_num [LowR15B11.B,LowR15B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    have u12 := h
    · apply LowR15B12.block_ok s
      norm_num [LowR15B12.B,LowR15B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
  · apply LowR15B13.block_ok s
    norm_num [h,LowR15B13.B,LowR15B13.F,Span.Has]
  · apply LowR15B14.block_ok s
    norm_num [h,LowR15B14.B,LowR15B14.F,Span.Has]
  · apply LowR15B15.block_ok s
    norm_num [h,LowR15B15.B,LowR15B15.F,Span.Has]
  · apply LowR15B16.block_ok s
    norm_num [h,LowR15B16.B,LowR15B16.F,Span.Has]
end AllColours.Bounded
