module

public import Sparse
public import LowR25B0Check
public import LowR25B1Check
public import LowR25B2Check
public import LowR25B3Check
public import LowR25B4Check
public import LowR25B5Check
public import LowR25B6Check
public import LowR25B7Check
public import LowR25B8Check
public import LowR25B9Check
public import LowR25B10Check
public import LowR25B11Check
public import LowR25B12Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_25 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 25 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13473333333/10000000000) with u0|h1
    · apply LowR25B0.block_ok s
      norm_num [LowR25B0.B,LowR25B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13633333333/10000000000) with u1|h2
    · apply LowR25B1.block_ok s
      norm_num [LowR25B1.B,LowR25B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13803333333/10000000000) with u2|h3
    · apply LowR25B2.block_ok s
      norm_num [LowR25B2.B,LowR25B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13993333333/10000000000) with u3|h4
    · apply LowR25B3.block_ok s
      norm_num [LowR25B3.B,LowR25B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14213333333/10000000000) with u4|h5
    · apply LowR25B4.block_ok s
      norm_num [LowR25B4.B,LowR25B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14443333333/10000000000) with u5|h6
    · apply LowR25B5.block_ok s
      norm_num [LowR25B5.B,LowR25B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14683333333/10000000000) with u6|h7
    · apply LowR25B6.block_ok s
      norm_num [LowR25B6.B,LowR25B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14953333333/10000000000) with u7|h8
    · apply LowR25B7.block_ok s
      norm_num [LowR25B7.B,LowR25B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    have u8 := h
    · apply LowR25B8.block_ok s
      norm_num [LowR25B8.B,LowR25B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
  · apply LowR25B9.block_ok s
    norm_num [h,LowR25B9.B,LowR25B9.F,Span.Has]
  · apply LowR25B10.block_ok s
    norm_num [h,LowR25B10.B,LowR25B10.F,Span.Has]
  · apply LowR25B11.block_ok s
    norm_num [h,LowR25B11.B,LowR25B11.F,Span.Has]
  · apply LowR25B12.block_ok s
    norm_num [h,LowR25B12.B,LowR25B12.F,Span.Has]
end AllColours.Bounded
