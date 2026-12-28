module

public import Sparse
public import LowR9B0Check
public import LowR9B1Check
public import LowR9B2Check
public import LowR9B3Check
public import LowR9B4Check
public import LowR9B5Check
public import LowR9B6Check
public import LowR9B7Check
public import LowR9B8Check
public import LowR9B9Check
public import LowR9B10Check
public import LowR9B11Check
public import LowR9B12Check
public import LowR9B13Check
public import LowR9B14Check
public import LowR9B15Check
public import LowR9B16Check
public import LowR9B17Check
public import LowR9B18Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_9 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 9 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13423333333/10000000000) with u0|h1
    · apply LowR9B0.block_ok s
      norm_num [LowR9B0.B,LowR9B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13523333333/10000000000) with u1|h2
    · apply LowR9B1.block_ok s
      norm_num [LowR9B1.B,LowR9B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13623333333/10000000000) with u2|h3
    · apply LowR9B2.block_ok s
      norm_num [LowR9B2.B,LowR9B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13733333333/10000000000) with u3|h4
    · apply LowR9B3.block_ok s
      norm_num [LowR9B3.B,LowR9B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13853333333/10000000000) with u4|h5
    · apply LowR9B4.block_ok s
      norm_num [LowR9B4.B,LowR9B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13973333333/10000000000) with u5|h6
    · apply LowR9B5.block_ok s
      norm_num [LowR9B5.B,LowR9B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14093333333/10000000000) with u6|h7
    · apply LowR9B6.block_ok s
      norm_num [LowR9B6.B,LowR9B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14213333333/10000000000) with u7|h8
    · apply LowR9B7.block_ok s
      norm_num [LowR9B7.B,LowR9B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14343333333/10000000000) with u8|h9
    · apply LowR9B8.block_ok s
      norm_num [LowR9B8.B,LowR9B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14483333333/10000000000) with u9|h10
    · apply LowR9B9.block_ok s
      norm_num [LowR9B9.B,LowR9B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14623333333/10000000000) with u10|h11
    · apply LowR9B10.block_ok s
      norm_num [LowR9B10.B,LowR9B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14743333333/10000000000) with u11|h12
    · apply LowR9B11.block_ok s
      norm_num [LowR9B11.B,LowR9B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    rcases le_total (a/b) (14863333333/10000000000) with u12|h13
    · apply LowR9B12.block_ok s
      norm_num [LowR9B12.B,LowR9B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
    rcases le_total (a/b) (14993333333/10000000000) with u13|h14
    · apply LowR9B13.block_ok s
      norm_num [LowR9B13.B,LowR9B13.F,Span.Has]
      constructor <;> linarith only [h13,u13]
    have u14 := h
    · apply LowR9B14.block_ok s
      norm_num [LowR9B14.B,LowR9B14.F,Span.Has]
      constructor <;> linarith only [h14,u14]
  · apply LowR9B15.block_ok s
    norm_num [h,LowR9B15.B,LowR9B15.F,Span.Has]
  · apply LowR9B16.block_ok s
    norm_num [h,LowR9B16.B,LowR9B16.F,Span.Has]
  · apply LowR9B17.block_ok s
    norm_num [h,LowR9B17.B,LowR9B17.F,Span.Has]
  · apply LowR9B18.block_ok s
    norm_num [h,LowR9B18.B,LowR9B18.F,Span.Has]
end AllColours.Bounded
