module

public import Sparse
public import LowR28B0Check
public import LowR28B1Check
public import LowR28B2Check
public import LowR28B3Check
public import LowR28B4Check
public import LowR28B5Check
public import LowR28B6Check
public import LowR28B7Check
public import LowR28B8Check
public import LowR28B9Check
public import LowR28B10Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_28 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 28 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13533333333/10000000000) with u0|h1
    · apply LowR28B0.block_ok s
      norm_num [LowR28B0.B,LowR28B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13753333333/10000000000) with u1|h2
    · apply LowR28B1.block_ok s
      norm_num [LowR28B1.B,LowR28B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13983333333/10000000000) with u2|h3
    · apply LowR28B2.block_ok s
      norm_num [LowR28B2.B,LowR28B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14233333333/10000000000) with u3|h4
    · apply LowR28B3.block_ok s
      norm_num [LowR28B3.B,LowR28B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14523333333/10000000000) with u4|h5
    · apply LowR28B4.block_ok s
      norm_num [LowR28B4.B,LowR28B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14863333333/10000000000) with u5|h6
    · apply LowR28B5.block_ok s
      norm_num [LowR28B5.B,LowR28B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    have u6 := h
    · apply LowR28B6.block_ok s
      norm_num [LowR28B6.B,LowR28B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
  · apply LowR28B7.block_ok s
    norm_num [h,LowR28B7.B,LowR28B7.F,Span.Has]
  · apply LowR28B8.block_ok s
    norm_num [h,LowR28B8.B,LowR28B8.F,Span.Has]
  · apply LowR28B9.block_ok s
    norm_num [h,LowR28B9.B,LowR28B9.F,Span.Has]
  · apply LowR28B10.block_ok s
    norm_num [h,LowR28B10.B,LowR28B10.F,Span.Has]
end AllColours.Bounded
