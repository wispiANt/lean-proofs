module

public import Sparse
public import LowR7B0Check
public import LowR7B1Check
public import LowR7B2Check
public import LowR7B3Check
public import LowR7B4Check
public import LowR7B5Check
public import LowR7B6Check
public import LowR7B7Check
public import LowR7B8Check
public import LowR7B9Check
public import LowR7B10Check
public import LowR7B11Check
public import LowR7B12Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_7 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 7 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13453333333/10000000000) with u0|h1
    · apply LowR7B0.block_ok s
      norm_num [LowR7B0.B,LowR7B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13623333333/10000000000) with u1|h2
    · apply LowR7B1.block_ok s
      norm_num [LowR7B1.B,LowR7B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13813333333/10000000000) with u2|h3
    · apply LowR7B2.block_ok s
      norm_num [LowR7B2.B,LowR7B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (14013333333/10000000000) with u3|h4
    · apply LowR7B3.block_ok s
      norm_num [LowR7B3.B,LowR7B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14213333333/10000000000) with u4|h5
    · apply LowR7B4.block_ok s
      norm_num [LowR7B4.B,LowR7B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14423333333/10000000000) with u5|h6
    · apply LowR7B5.block_ok s
      norm_num [LowR7B5.B,LowR7B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14623333333/10000000000) with u6|h7
    · apply LowR7B6.block_ok s
      norm_num [LowR7B6.B,LowR7B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14813333333/10000000000) with u7|h8
    · apply LowR7B7.block_ok s
      norm_num [LowR7B7.B,LowR7B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    have u8 := h
    · apply LowR7B8.block_ok s
      norm_num [LowR7B8.B,LowR7B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
  · apply LowR7B9.block_ok s
    norm_num [h,LowR7B9.B,LowR7B9.F,Span.Has]
  · apply LowR7B10.block_ok s
    norm_num [h,LowR7B10.B,LowR7B10.F,Span.Has]
  · apply LowR7B11.block_ok s
    norm_num [h,LowR7B11.B,LowR7B11.F,Span.Has]
  · apply LowR7B12.block_ok s
    norm_num [h,LowR7B12.B,LowR7B12.F,Span.Has]
end AllColours.Bounded
