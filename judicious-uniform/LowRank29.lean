module

public import Sparse
public import LowR29B0Check
public import LowR29B1Check
public import LowR29B2Check
public import LowR29B3Check
public import LowR29B4Check
public import LowR29B5Check
public import LowR29B6Check
public import LowR29B7Check
public import LowR29B8Check
public import LowR29B9Check
public import LowR29B10Check
public import LowR29B11Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_29 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 29 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13523333333/10000000000) with u0|h1
    · apply LowR29B0.block_ok s
      norm_num [LowR29B0.B,LowR29B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13723333333/10000000000) with u1|h2
    · apply LowR29B1.block_ok s
      norm_num [LowR29B1.B,LowR29B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13933333333/10000000000) with u2|h3
    · apply LowR29B2.block_ok s
      norm_num [LowR29B2.B,LowR29B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14153333333/10000000000) with u3|h4
    · apply LowR29B3.block_ok s
      norm_num [LowR29B3.B,LowR29B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14393333333/10000000000) with u4|h5
    · apply LowR29B4.block_ok s
      norm_num [LowR29B4.B,LowR29B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14663333333/10000000000) with u5|h6
    · apply LowR29B5.block_ok s
      norm_num [LowR29B5.B,LowR29B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14943333333/10000000000) with u6|h7
    · apply LowR29B6.block_ok s
      norm_num [LowR29B6.B,LowR29B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    have u7 := h
    · apply LowR29B7.block_ok s
      norm_num [LowR29B7.B,LowR29B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
  · apply LowR29B8.block_ok s
    norm_num [h,LowR29B8.B,LowR29B8.F,Span.Has]
  · apply LowR29B9.block_ok s
    norm_num [h,LowR29B9.B,LowR29B9.F,Span.Has]
  · apply LowR29B10.block_ok s
    norm_num [h,LowR29B10.B,LowR29B10.F,Span.Has]
  · apply LowR29B11.block_ok s
    norm_num [h,LowR29B11.B,LowR29B11.F,Span.Has]
end AllColours.Bounded
