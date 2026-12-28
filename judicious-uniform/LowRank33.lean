module

public import Sparse
public import LowR33B0Check
public import LowR33B1Check
public import LowR33B2Check
public import LowR33B3Check
public import LowR33B4Check
public import LowR33B5Check
public import LowR33B6Check
public import LowR33B7Check
public import LowR33B8Check
public import LowR33B9Check
public import LowR33B10Check
public import LowR33B11Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_33 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 33 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13508333333/10000000000) with u0|h1
    · apply LowR33B0.block_ok s
      norm_num [LowR33B0.B,LowR33B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13683333333/10000000000) with u1|h2
    · apply LowR33B1.block_ok s
      norm_num [LowR33B1.B,LowR33B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13883333333/10000000000) with u2|h3
    · apply LowR33B2.block_ok s
      norm_num [LowR33B2.B,LowR33B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14083333333/10000000000) with u3|h4
    · apply LowR33B3.block_ok s
      norm_num [LowR33B3.B,LowR33B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14333333333/10000000000) with u4|h5
    · apply LowR33B4.block_ok s
      norm_num [LowR33B4.B,LowR33B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14583333333/10000000000) with u5|h6
    · apply LowR33B5.block_ok s
      norm_num [LowR33B5.B,LowR33B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14883333333/10000000000) with u6|h7
    · apply LowR33B6.block_ok s
      norm_num [LowR33B6.B,LowR33B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    have u7 := h
    · apply LowR33B7.block_ok s
      norm_num [LowR33B7.B,LowR33B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
  · apply LowR33B8.block_ok s
    norm_num [h,LowR33B8.B,LowR33B8.F,Span.Has]
  · apply LowR33B9.block_ok s
    norm_num [h,LowR33B9.B,LowR33B9.F,Span.Has]
  · apply LowR33B10.block_ok s
    norm_num [h,LowR33B10.B,LowR33B10.F,Span.Has]
  · apply LowR33B11.block_ok s
    norm_num [h,LowR33B11.B,LowR33B11.F,Span.Has]
end AllColours.Bounded
