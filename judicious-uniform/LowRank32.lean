module

public import Sparse
public import LowR32B0Check
public import LowR32B1Check
public import LowR32B2Check
public import LowR32B3Check
public import LowR32B4Check
public import LowR32B5Check
public import LowR32B6Check
public import LowR32B7Check
public import LowR32B8Check
public import LowR32B9Check
public import LowR32B10Check
public import LowR32B11Check
public import LowR32B12Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_32 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 32 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13458333333/10000000000) with u0|h1
    · apply LowR32B0.block_ok s
      norm_num [LowR32B0.B,LowR32B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13608333333/10000000000) with u1|h2
    · apply LowR32B1.block_ok s
      norm_num [LowR32B1.B,LowR32B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13783333333/10000000000) with u2|h3
    · apply LowR32B2.block_ok s
      norm_num [LowR32B2.B,LowR32B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13983333333/10000000000) with u3|h4
    · apply LowR32B3.block_ok s
      norm_num [LowR32B3.B,LowR32B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14183333333/10000000000) with u4|h5
    · apply LowR32B4.block_ok s
      norm_num [LowR32B4.B,LowR32B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14383333333/10000000000) with u5|h6
    · apply LowR32B5.block_ok s
      norm_num [LowR32B5.B,LowR32B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14633333333/10000000000) with u6|h7
    · apply LowR32B6.block_ok s
      norm_num [LowR32B6.B,LowR32B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14883333333/10000000000) with u7|h8
    · apply LowR32B7.block_ok s
      norm_num [LowR32B7.B,LowR32B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    have u8 := h
    · apply LowR32B8.block_ok s
      norm_num [LowR32B8.B,LowR32B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
  · apply LowR32B9.block_ok s
    norm_num [h,LowR32B9.B,LowR32B9.F,Span.Has]
  · apply LowR32B10.block_ok s
    norm_num [h,LowR32B10.B,LowR32B10.F,Span.Has]
  · apply LowR32B11.block_ok s
    norm_num [h,LowR32B11.B,LowR32B11.F,Span.Has]
  · apply LowR32B12.block_ok s
    norm_num [h,LowR32B12.B,LowR32B12.F,Span.Has]
end AllColours.Bounded
