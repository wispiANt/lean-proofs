module

public import Sparse
public import LowR22B0Check
public import LowR22B1Check
public import LowR22B2Check
public import LowR22B3Check
public import LowR22B4Check
public import LowR22B5Check
public import LowR22B6Check
public import LowR22B7Check
public import LowR22B8Check
public import LowR22B9Check
public import LowR22B10Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_22 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 22 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13523333333/10000000000) with u0|h1
    · apply LowR22B0.block_ok s
      norm_num [LowR22B0.B,LowR22B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13723333333/10000000000) with u1|h2
    · apply LowR22B1.block_ok s
      norm_num [LowR22B1.B,LowR22B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13943333333/10000000000) with u2|h3
    · apply LowR22B2.block_ok s
      norm_num [LowR22B2.B,LowR22B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14183333333/10000000000) with u3|h4
    · apply LowR22B3.block_ok s
      norm_num [LowR22B3.B,LowR22B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14453333333/10000000000) with u4|h5
    · apply LowR22B4.block_ok s
      norm_num [LowR22B4.B,LowR22B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14733333333/10000000000) with u5|h6
    · apply LowR22B5.block_ok s
      norm_num [LowR22B5.B,LowR22B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    have u6 := h
    · apply LowR22B6.block_ok s
      norm_num [LowR22B6.B,LowR22B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
  · apply LowR22B7.block_ok s
    norm_num [h,LowR22B7.B,LowR22B7.F,Span.Has]
  · apply LowR22B8.block_ok s
    norm_num [h,LowR22B8.B,LowR22B8.F,Span.Has]
  · apply LowR22B9.block_ok s
    norm_num [h,LowR22B9.B,LowR22B9.F,Span.Has]
  · apply LowR22B10.block_ok s
    norm_num [h,LowR22B10.B,LowR22B10.F,Span.Has]
end AllColours.Bounded
