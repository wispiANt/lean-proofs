module

public import Sparse
public import LowR30B0Check
public import LowR30B1Check
public import LowR30B2Check
public import LowR30B3Check
public import LowR30B4Check
public import LowR30B5Check
public import LowR30B6Check
public import LowR30B7Check
public import LowR30B8Check
public import LowR30B9Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_30 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 30 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13533333333/10000000000) with u0|h1
    · apply LowR30B0.block_ok s
      norm_num [LowR30B0.B,LowR30B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13793333333/10000000000) with u1|h2
    · apply LowR30B1.block_ok s
      norm_num [LowR30B1.B,LowR30B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (14073333333/10000000000) with u2|h3
    · apply LowR30B2.block_ok s
      norm_num [LowR30B2.B,LowR30B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14393333333/10000000000) with u3|h4
    · apply LowR30B3.block_ok s
      norm_num [LowR30B3.B,LowR30B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14763333333/10000000000) with u4|h5
    · apply LowR30B4.block_ok s
      norm_num [LowR30B4.B,LowR30B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    have u5 := h
    · apply LowR30B5.block_ok s
      norm_num [LowR30B5.B,LowR30B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
  · apply LowR30B6.block_ok s
    norm_num [h,LowR30B6.B,LowR30B6.F,Span.Has]
  · apply LowR30B7.block_ok s
    norm_num [h,LowR30B7.B,LowR30B7.F,Span.Has]
  · apply LowR30B8.block_ok s
    norm_num [h,LowR30B8.B,LowR30B8.F,Span.Has]
  · apply LowR30B9.block_ok s
    norm_num [h,LowR30B9.B,LowR30B9.F,Span.Has]
end AllColours.Bounded
