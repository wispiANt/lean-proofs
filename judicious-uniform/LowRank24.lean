module

public import Sparse
public import LowR24B0Check
public import LowR24B1Check
public import LowR24B2Check
public import LowR24B3Check
public import LowR24B4Check
public import LowR24B5Check
public import LowR24B6Check
public import LowR24B7Check
public import LowR24B8Check
public import LowR24B9Check
public import LowR24B10Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_24 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 24 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13523333333/10000000000) with u0|h1
    · apply LowR24B0.block_ok s
      norm_num [LowR24B0.B,LowR24B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13723333333/10000000000) with u1|h2
    · apply LowR24B1.block_ok s
      norm_num [LowR24B1.B,LowR24B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13943333333/10000000000) with u2|h3
    · apply LowR24B2.block_ok s
      norm_num [LowR24B2.B,LowR24B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14193333333/10000000000) with u3|h4
    · apply LowR24B3.block_ok s
      norm_num [LowR24B3.B,LowR24B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14453333333/10000000000) with u4|h5
    · apply LowR24B4.block_ok s
      norm_num [LowR24B4.B,LowR24B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14743333333/10000000000) with u5|h6
    · apply LowR24B5.block_ok s
      norm_num [LowR24B5.B,LowR24B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    have u6 := h
    · apply LowR24B6.block_ok s
      norm_num [LowR24B6.B,LowR24B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
  · apply LowR24B7.block_ok s
    norm_num [h,LowR24B7.B,LowR24B7.F,Span.Has]
  · apply LowR24B8.block_ok s
    norm_num [h,LowR24B8.B,LowR24B8.F,Span.Has]
  · apply LowR24B9.block_ok s
    norm_num [h,LowR24B9.B,LowR24B9.F,Span.Has]
  · apply LowR24B10.block_ok s
    norm_num [h,LowR24B10.B,LowR24B10.F,Span.Has]
end AllColours.Bounded
