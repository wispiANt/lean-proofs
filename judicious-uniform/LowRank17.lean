module

public import Sparse
public import LowR17B0Check
public import LowR17B1Check
public import LowR17B2Check
public import LowR17B3Check
public import LowR17B4Check
public import LowR17B5Check
public import LowR17B6Check
public import LowR17B7Check
public import LowR17B8Check
public import LowR17B9Check
public import LowR17B10Check
public import LowR17B11Check
public import LowR17B12Check
public import LowR17B13Check
public import LowR17B14Check
public import LowR17B15Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_17 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 17 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13423333333/10000000000) with u0|h1
    · apply LowR17B0.block_ok s
      norm_num [LowR17B0.B,LowR17B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13523333333/10000000000) with u1|h2
    · apply LowR17B1.block_ok s
      norm_num [LowR17B1.B,LowR17B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13633333333/10000000000) with u2|h3
    · apply LowR17B2.block_ok s
      norm_num [LowR17B2.B,LowR17B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13753333333/10000000000) with u3|h4
    · apply LowR17B3.block_ok s
      norm_num [LowR17B3.B,LowR17B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13883333333/10000000000) with u4|h5
    · apply LowR17B4.block_ok s
      norm_num [LowR17B4.B,LowR17B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14023333333/10000000000) with u5|h6
    · apply LowR17B5.block_ok s
      norm_num [LowR17B5.B,LowR17B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14173333333/10000000000) with u6|h7
    · apply LowR17B6.block_ok s
      norm_num [LowR17B6.B,LowR17B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14333333333/10000000000) with u7|h8
    · apply LowR17B7.block_ok s
      norm_num [LowR17B7.B,LowR17B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14513333333/10000000000) with u8|h9
    · apply LowR17B8.block_ok s
      norm_num [LowR17B8.B,LowR17B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14703333333/10000000000) with u9|h10
    · apply LowR17B9.block_ok s
      norm_num [LowR17B9.B,LowR17B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14903333333/10000000000) with u10|h11
    · apply LowR17B10.block_ok s
      norm_num [LowR17B10.B,LowR17B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    have u11 := h
    · apply LowR17B11.block_ok s
      norm_num [LowR17B11.B,LowR17B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
  · apply LowR17B12.block_ok s
    norm_num [h,LowR17B12.B,LowR17B12.F,Span.Has]
  · apply LowR17B13.block_ok s
    norm_num [h,LowR17B13.B,LowR17B13.F,Span.Has]
  · apply LowR17B14.block_ok s
    norm_num [h,LowR17B14.B,LowR17B14.F,Span.Has]
  · apply LowR17B15.block_ok s
    norm_num [h,LowR17B15.B,LowR17B15.F,Span.Has]
end AllColours.Bounded
