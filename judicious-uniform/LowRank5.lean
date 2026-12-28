module

public import Sparse
public import LowR5B0Check
public import LowR5B1Check
public import LowR5B2Check
public import LowR5B3Check
public import LowR5B4Check
public import LowR5B5Check
public import LowR5B6Check
public import LowR5B7Check
public import LowR5B8Check
public import LowR5B9Check
public import LowR5B10Check
public import LowR5B11Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_5 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 5 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13453333333/10000000000) with u0|h1
    · apply LowR5B0.block_ok s
      norm_num [LowR5B0.B,LowR5B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13663333333/10000000000) with u1|h2
    · apply LowR5B1.block_ok s
      norm_num [LowR5B1.B,LowR5B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13903333333/10000000000) with u2|h3
    · apply LowR5B2.block_ok s
      norm_num [LowR5B2.B,LowR5B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14153333333/10000000000) with u3|h4
    · apply LowR5B3.block_ok s
      norm_num [LowR5B3.B,LowR5B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14393333333/10000000000) with u4|h5
    · apply LowR5B4.block_ok s
      norm_num [LowR5B4.B,LowR5B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14613333333/10000000000) with u5|h6
    · apply LowR5B5.block_ok s
      norm_num [LowR5B5.B,LowR5B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14823333333/10000000000) with u6|h7
    · apply LowR5B6.block_ok s
      norm_num [LowR5B6.B,LowR5B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    have u7 := h
    · apply LowR5B7.block_ok s
      norm_num [LowR5B7.B,LowR5B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
  · apply LowR5B8.block_ok s
    norm_num [h,LowR5B8.B,LowR5B8.F,Span.Has]
  · apply LowR5B9.block_ok s
    norm_num [h,LowR5B9.B,LowR5B9.F,Span.Has]
  · apply LowR5B10.block_ok s
    norm_num [h,LowR5B10.B,LowR5B10.F,Span.Has]
  · apply LowR5B11.block_ok s
    norm_num [h,LowR5B11.B,LowR5B11.F,Span.Has]
end AllColours.Bounded
