module

public import Sparse
public import LowR26B0Check
public import LowR26B1Check
public import LowR26B2Check
public import LowR26B3Check
public import LowR26B4Check
public import LowR26B5Check
public import LowR26B6Check
public import LowR26B7Check
public import LowR26B8Check
public import LowR26B9Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_26 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 26 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13533333333/10000000000) with u0|h1
    · apply LowR26B0.block_ok s
      norm_num [LowR26B0.B,LowR26B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13773333333/10000000000) with u1|h2
    · apply LowR26B1.block_ok s
      norm_num [LowR26B1.B,LowR26B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (14053333333/10000000000) with u2|h3
    · apply LowR26B2.block_ok s
      norm_num [LowR26B2.B,LowR26B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14353333333/10000000000) with u3|h4
    · apply LowR26B3.block_ok s
      norm_num [LowR26B3.B,LowR26B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14693333333/10000000000) with u4|h5
    · apply LowR26B4.block_ok s
      norm_num [LowR26B4.B,LowR26B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    have u5 := h
    · apply LowR26B5.block_ok s
      norm_num [LowR26B5.B,LowR26B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
  · apply LowR26B6.block_ok s
    norm_num [h,LowR26B6.B,LowR26B6.F,Span.Has]
  · apply LowR26B7.block_ok s
    norm_num [h,LowR26B7.B,LowR26B7.F,Span.Has]
  · apply LowR26B8.block_ok s
    norm_num [h,LowR26B8.B,LowR26B8.F,Span.Has]
  · apply LowR26B9.block_ok s
    norm_num [h,LowR26B9.B,LowR26B9.F,Span.Has]
end AllColours.Bounded
