module

public import Sparse
public import LowR18B0Check
public import LowR18B1Check
public import LowR18B2Check
public import LowR18B3Check
public import LowR18B4Check
public import LowR18B5Check
public import LowR18B6Check
public import LowR18B7Check
public import LowR18B8Check
public import LowR18B9Check
public import LowR18B10Check
public import LowR18B11Check
public import LowR18B12Check
public import LowR18B13Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_18 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 18 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13443333333/10000000000) with u0|h1
    · apply LowR18B0.block_ok s
      norm_num [LowR18B0.B,LowR18B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13563333333/10000000000) with u1|h2
    · apply LowR18B1.block_ok s
      norm_num [LowR18B1.B,LowR18B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13693333333/10000000000) with u2|h3
    · apply LowR18B2.block_ok s
      norm_num [LowR18B2.B,LowR18B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13843333333/10000000000) with u3|h4
    · apply LowR18B3.block_ok s
      norm_num [LowR18B3.B,LowR18B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14003333333/10000000000) with u4|h5
    · apply LowR18B4.block_ok s
      norm_num [LowR18B4.B,LowR18B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14173333333/10000000000) with u5|h6
    · apply LowR18B5.block_ok s
      norm_num [LowR18B5.B,LowR18B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14363333333/10000000000) with u6|h7
    · apply LowR18B6.block_ok s
      norm_num [LowR18B6.B,LowR18B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14573333333/10000000000) with u7|h8
    · apply LowR18B7.block_ok s
      norm_num [LowR18B7.B,LowR18B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14793333333/10000000000) with u8|h9
    · apply LowR18B8.block_ok s
      norm_num [LowR18B8.B,LowR18B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    have u9 := h
    · apply LowR18B9.block_ok s
      norm_num [LowR18B9.B,LowR18B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
  · apply LowR18B10.block_ok s
    norm_num [h,LowR18B10.B,LowR18B10.F,Span.Has]
  · apply LowR18B11.block_ok s
    norm_num [h,LowR18B11.B,LowR18B11.F,Span.Has]
  · apply LowR18B12.block_ok s
    norm_num [h,LowR18B12.B,LowR18B12.F,Span.Has]
  · apply LowR18B13.block_ok s
    norm_num [h,LowR18B13.B,LowR18B13.F,Span.Has]
end AllColours.Bounded
