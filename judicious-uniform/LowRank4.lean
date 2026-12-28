module

public import Sparse
public import LowR4B0Check
public import LowR4B1Check
public import LowR4B2Check
public import LowR4B3Check
public import LowR4B4Check
public import LowR4B5Check
public import LowR4B6Check
public import LowR4B7Check
public import LowR4B8Check
public import LowR4B9Check
public import LowR4B10Check
public import LowR4B11Check
public import LowR4B12Check
public import LowR4B13Check
public import LowR4B14Check
public import Hard4Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_4 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 4 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13453333333/10000000000) with u0|h1
    · apply LowR4B0.block_ok s
      norm_num [LowR4B0.B,LowR4B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13613333333/10000000000) with u1|h2
    · apply LowR4B1.block_ok s
      norm_num [LowR4B1.B,LowR4B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13783333333/10000000000) with u2|h3
    · apply LowR4B2.block_ok s
      norm_num [LowR4B2.B,LowR4B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13943333333/10000000000) with u3|h4
    · apply LowR4B3.block_ok s
      norm_num [LowR4B3.B,LowR4B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14103333333/10000000000) with u4|h5
    · apply LowR4B4.block_ok s
      norm_num [LowR4B4.B,LowR4B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14253333333/10000000000) with u5|h6
    · apply LowR4B5.block_ok s
      norm_num [LowR4B5.B,LowR4B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14393333333/10000000000) with u6|h7
    · apply LowR4B6.block_ok s
      norm_num [LowR4B6.B,LowR4B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14533333333/10000000000) with u7|h8
    · apply LowR4B7.block_ok s
      norm_num [LowR4B7.B,LowR4B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14663333333/10000000000) with u8|h9
    · apply LowR4B8.block_ok s
      norm_num [LowR4B8.B,LowR4B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14793333333/10000000000) with u9|h10
    · apply LowR4B9.block_ok s
      norm_num [LowR4B9.B,LowR4B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14913333333/10000000000) with u10|h11
    · apply LowR4B10.block_ok s
      norm_num [LowR4B10.B,LowR4B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    have u11 := h
    · apply LowR4B11.block_ok s
      norm_num [LowR4B11.B,LowR4B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
  · apply LowR4B12.block_ok s
    norm_num [h,LowR4B12.B,LowR4B12.F,Span.Has]
  · apply LowR4B13.block_ok s
    norm_num [h,LowR4B13.B,LowR4B13.F,Span.Has]
  · apply LowR4B14.block_ok s
    norm_num [h,LowR4B14.B,LowR4B14.F,Span.Has]
  · apply Hard4.block_ok s
    norm_num [h,Hard4.B,Hard4.F,Span.Has]
end AllColours.Bounded
