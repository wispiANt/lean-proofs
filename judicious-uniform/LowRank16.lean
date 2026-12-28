module

public import Sparse
public import LowR16B0Check
public import LowR16B1Check
public import LowR16B2Check
public import LowR16B3Check
public import LowR16B4Check
public import LowR16B5Check
public import LowR16B6Check
public import LowR16B7Check
public import LowR16B8Check
public import LowR16B9Check
public import LowR16B10Check
public import LowR16B11Check
public import LowR16B12Check
public import LowR16B13Check
public import LowR16B14Check
public import LowR16B15Check
public import LowR16B16Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_16 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 16 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13413333333/10000000000) with u0|h1
    · apply LowR16B0.block_ok s
      norm_num [LowR16B0.B,LowR16B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13503333333/10000000000) with u1|h2
    · apply LowR16B1.block_ok s
      norm_num [LowR16B1.B,LowR16B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13603333333/10000000000) with u2|h3
    · apply LowR16B2.block_ok s
      norm_num [LowR16B2.B,LowR16B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13713333333/10000000000) with u3|h4
    · apply LowR16B3.block_ok s
      norm_num [LowR16B3.B,LowR16B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13833333333/10000000000) with u4|h5
    · apply LowR16B4.block_ok s
      norm_num [LowR16B4.B,LowR16B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13963333333/10000000000) with u5|h6
    · apply LowR16B5.block_ok s
      norm_num [LowR16B5.B,LowR16B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14103333333/10000000000) with u6|h7
    · apply LowR16B6.block_ok s
      norm_num [LowR16B6.B,LowR16B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14253333333/10000000000) with u7|h8
    · apply LowR16B7.block_ok s
      norm_num [LowR16B7.B,LowR16B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14413333333/10000000000) with u8|h9
    · apply LowR16B8.block_ok s
      norm_num [LowR16B8.B,LowR16B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14583333333/10000000000) with u9|h10
    · apply LowR16B9.block_ok s
      norm_num [LowR16B9.B,LowR16B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14753333333/10000000000) with u10|h11
    · apply LowR16B10.block_ok s
      norm_num [LowR16B10.B,LowR16B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14933333333/10000000000) with u11|h12
    · apply LowR16B11.block_ok s
      norm_num [LowR16B11.B,LowR16B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    have u12 := h
    · apply LowR16B12.block_ok s
      norm_num [LowR16B12.B,LowR16B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
  · apply LowR16B13.block_ok s
    norm_num [h,LowR16B13.B,LowR16B13.F,Span.Has]
  · apply LowR16B14.block_ok s
    norm_num [h,LowR16B14.B,LowR16B14.F,Span.Has]
  · apply LowR16B15.block_ok s
    norm_num [h,LowR16B15.B,LowR16B15.F,Span.Has]
  · apply LowR16B16.block_ok s
    norm_num [h,LowR16B16.B,LowR16B16.F,Span.Has]
end AllColours.Bounded
