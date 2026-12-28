module

public import Sparse
public import LowR21B0Check
public import LowR21B1Check
public import LowR21B2Check
public import LowR21B3Check
public import LowR21B4Check
public import LowR21B5Check
public import LowR21B6Check
public import LowR21B7Check
public import LowR21B8Check
public import LowR21B9Check
public import LowR21B10Check
public import LowR21B11Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_21 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 21 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13493333333/10000000000) with u0|h1
    · apply LowR21B0.block_ok s
      norm_num [LowR21B0.B,LowR21B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13663333333/10000000000) with u1|h2
    · apply LowR21B1.block_ok s
      norm_num [LowR21B1.B,LowR21B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13843333333/10000000000) with u2|h3
    · apply LowR21B2.block_ok s
      norm_num [LowR21B2.B,LowR21B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14043333333/10000000000) with u3|h4
    · apply LowR21B3.block_ok s
      norm_num [LowR21B3.B,LowR21B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14263333333/10000000000) with u4|h5
    · apply LowR21B4.block_ok s
      norm_num [LowR21B4.B,LowR21B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14513333333/10000000000) with u5|h6
    · apply LowR21B5.block_ok s
      norm_num [LowR21B5.B,LowR21B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14773333333/10000000000) with u6|h7
    · apply LowR21B6.block_ok s
      norm_num [LowR21B6.B,LowR21B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    have u7 := h
    · apply LowR21B7.block_ok s
      norm_num [LowR21B7.B,LowR21B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
  · apply LowR21B8.block_ok s
    norm_num [h,LowR21B8.B,LowR21B8.F,Span.Has]
  · apply LowR21B9.block_ok s
    norm_num [h,LowR21B9.B,LowR21B9.F,Span.Has]
  · apply LowR21B10.block_ok s
    norm_num [h,LowR21B10.B,LowR21B10.F,Span.Has]
  · apply LowR21B11.block_ok s
    norm_num [h,LowR21B11.B,LowR21B11.F,Span.Has]
end AllColours.Bounded
