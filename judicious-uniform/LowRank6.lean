module

public import Sparse
public import LowR6B0Check
public import LowR6B1Check
public import LowR6B2Check
public import LowR6B3Check
public import LowR6B4Check
public import LowR6B5Check
public import LowR6B6Check
public import LowR6B7Check
public import LowR6B8Check
public import LowR6B9Check
public import LowR6B10Check
public import LowR6B11Check
public import LowR6B12Check
public import LowR6B13Check
public import LowR6B14Check
public import LowR6B15Check
public import LowR6B16Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_6 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 6 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13453333333/10000000000) with u0|h1
    · apply LowR6B0.block_ok s
      norm_num [LowR6B0.B,LowR6B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13603333333/10000000000) with u1|h2
    · apply LowR6B1.block_ok s
      norm_num [LowR6B1.B,LowR6B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13753333333/10000000000) with u2|h3
    · apply LowR6B2.block_ok s
      norm_num [LowR6B2.B,LowR6B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13903333333/10000000000) with u3|h4
    · apply LowR6B3.block_ok s
      norm_num [LowR6B3.B,LowR6B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14053333333/10000000000) with u4|h5
    · apply LowR6B4.block_ok s
      norm_num [LowR6B4.B,LowR6B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14203333333/10000000000) with u5|h6
    · apply LowR6B5.block_ok s
      norm_num [LowR6B5.B,LowR6B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14353333333/10000000000) with u6|h7
    · apply LowR6B6.block_ok s
      norm_num [LowR6B6.B,LowR6B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14493333333/10000000000) with u7|h8
    · apply LowR6B7.block_ok s
      norm_num [LowR6B7.B,LowR6B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14623333333/10000000000) with u8|h9
    · apply LowR6B8.block_ok s
      norm_num [LowR6B8.B,LowR6B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14743333333/10000000000) with u9|h10
    · apply LowR6B9.block_ok s
      norm_num [LowR6B9.B,LowR6B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14863333333/10000000000) with u10|h11
    · apply LowR6B10.block_ok s
      norm_num [LowR6B10.B,LowR6B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14973333333/10000000000) with u11|h12
    · apply LowR6B11.block_ok s
      norm_num [LowR6B11.B,LowR6B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    have u12 := h
    · apply LowR6B12.block_ok s
      norm_num [LowR6B12.B,LowR6B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
  · apply LowR6B13.block_ok s
    norm_num [h,LowR6B13.B,LowR6B13.F,Span.Has]
  · apply LowR6B14.block_ok s
    norm_num [h,LowR6B14.B,LowR6B14.F,Span.Has]
  · apply LowR6B15.block_ok s
    norm_num [h,LowR6B15.B,LowR6B15.F,Span.Has]
  · apply LowR6B16.block_ok s
    norm_num [h,LowR6B16.B,LowR6B16.F,Span.Has]
end AllColours.Bounded
