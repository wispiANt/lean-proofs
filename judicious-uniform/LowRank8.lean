module

public import Sparse
public import LowR8B0Check
public import LowR8B1Check
public import LowR8B2Check
public import LowR8B3Check
public import LowR8B4Check
public import LowR8B5Check
public import LowR8B6Check
public import LowR8B7Check
public import LowR8B8Check
public import LowR8B9Check
public import LowR8B10Check
public import LowR8B11Check
public import LowR8B12Check
public import LowR8B13Check
public import LowR8B14Check
public import Hard8Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_8 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 8 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13453333333/10000000000) with u0|h1
    · apply LowR8B0.block_ok s
      norm_num [LowR8B0.B,LowR8B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13583333333/10000000000) with u1|h2
    · apply LowR8B1.block_ok s
      norm_num [LowR8B1.B,LowR8B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13723333333/10000000000) with u2|h3
    · apply LowR8B2.block_ok s
      norm_num [LowR8B2.B,LowR8B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13873333333/10000000000) with u3|h4
    · apply LowR8B3.block_ok s
      norm_num [LowR8B3.B,LowR8B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14023333333/10000000000) with u4|h5
    · apply LowR8B4.block_ok s
      norm_num [LowR8B4.B,LowR8B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14173333333/10000000000) with u5|h6
    · apply LowR8B5.block_ok s
      norm_num [LowR8B5.B,LowR8B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14333333333/10000000000) with u6|h7
    · apply LowR8B6.block_ok s
      norm_num [LowR8B6.B,LowR8B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14493333333/10000000000) with u7|h8
    · apply LowR8B7.block_ok s
      norm_num [LowR8B7.B,LowR8B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14643333333/10000000000) with u8|h9
    · apply LowR8B8.block_ok s
      norm_num [LowR8B8.B,LowR8B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14783333333/10000000000) with u9|h10
    · apply LowR8B9.block_ok s
      norm_num [LowR8B9.B,LowR8B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14923333333/10000000000) with u10|h11
    · apply LowR8B10.block_ok s
      norm_num [LowR8B10.B,LowR8B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    have u11 := h
    · apply LowR8B11.block_ok s
      norm_num [LowR8B11.B,LowR8B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
  · apply LowR8B12.block_ok s
    norm_num [h,LowR8B12.B,LowR8B12.F,Span.Has]
  · apply LowR8B13.block_ok s
    norm_num [h,LowR8B13.B,LowR8B13.F,Span.Has]
  · apply LowR8B14.block_ok s
    norm_num [h,LowR8B14.B,LowR8B14.F,Span.Has]
  · apply Hard8.block_ok s
    norm_num [h,Hard8.B,Hard8.F,Span.Has]
end AllColours.Bounded
