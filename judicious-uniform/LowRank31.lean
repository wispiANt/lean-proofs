module

public import Sparse
public import LowR31B0Check
public import LowR31B1Check
public import LowR31B2Check
public import LowR31B3Check
public import LowR31B4Check
public import LowR31B5Check
public import LowR31B6Check
public import LowR31B7Check
public import LowR31B8Check
public import LowR31B9Check
public import LowR31B10Check
public import LowR31B11Check
public import LowR31B12Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_31 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 31 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13458333333/10000000000) with u0|h1
    · apply LowR31B0.block_ok s
      norm_num [LowR31B0.B,LowR31B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13608333333/10000000000) with u1|h2
    · apply LowR31B1.block_ok s
      norm_num [LowR31B1.B,LowR31B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13758333333/10000000000) with u2|h3
    · apply LowR31B2.block_ok s
      norm_num [LowR31B2.B,LowR31B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13933333333/10000000000) with u3|h4
    · apply LowR31B3.block_ok s
      norm_num [LowR31B3.B,LowR31B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14133333333/10000000000) with u4|h5
    · apply LowR31B4.block_ok s
      norm_num [LowR31B4.B,LowR31B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14333333333/10000000000) with u5|h6
    · apply LowR31B5.block_ok s
      norm_num [LowR31B5.B,LowR31B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14533333333/10000000000) with u6|h7
    · apply LowR31B6.block_ok s
      norm_num [LowR31B6.B,LowR31B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14783333333/10000000000) with u7|h8
    · apply LowR31B7.block_ok s
      norm_num [LowR31B7.B,LowR31B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    have u8 := h
    · apply LowR31B8.block_ok s
      norm_num [LowR31B8.B,LowR31B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
  · apply LowR31B9.block_ok s
    norm_num [h,LowR31B9.B,LowR31B9.F,Span.Has]
  · apply LowR31B10.block_ok s
    norm_num [h,LowR31B10.B,LowR31B10.F,Span.Has]
  · apply LowR31B11.block_ok s
    norm_num [h,LowR31B11.B,LowR31B11.F,Span.Has]
  · apply LowR31B12.block_ok s
    norm_num [h,LowR31B12.B,LowR31B12.F,Span.Has]
end AllColours.Bounded
