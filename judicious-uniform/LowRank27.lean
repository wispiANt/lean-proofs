module

public import Sparse
public import LowR27B0Check
public import LowR27B1Check
public import LowR27B2Check
public import LowR27B3Check
public import LowR27B4Check
public import LowR27B5Check
public import LowR27B6Check
public import LowR27B7Check
public import LowR27B8Check
public import LowR27B9Check
public import LowR27B10Check
public import LowR27B11Check
public import LowR27B12Check
public import LowR27B13Check
public import LowR27B14Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_27 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 27 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13453333333/10000000000) with u0|h1
    · apply LowR27B0.block_ok s
      norm_num [LowR27B0.B,LowR27B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13593333333/10000000000) with u1|h2
    · apply LowR27B1.block_ok s
      norm_num [LowR27B1.B,LowR27B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13733333333/10000000000) with u2|h3
    · apply LowR27B2.block_ok s
      norm_num [LowR27B2.B,LowR27B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13863333333/10000000000) with u3|h4
    · apply LowR27B3.block_ok s
      norm_num [LowR27B3.B,LowR27B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14003333333/10000000000) with u4|h5
    · apply LowR27B4.block_ok s
      norm_num [LowR27B4.B,LowR27B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14153333333/10000000000) with u5|h6
    · apply LowR27B5.block_ok s
      norm_num [LowR27B5.B,LowR27B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14323333333/10000000000) with u6|h7
    · apply LowR27B6.block_ok s
      norm_num [LowR27B6.B,LowR27B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14513333333/10000000000) with u7|h8
    · apply LowR27B7.block_ok s
      norm_num [LowR27B7.B,LowR27B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14723333333/10000000000) with u8|h9
    · apply LowR27B8.block_ok s
      norm_num [LowR27B8.B,LowR27B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14943333333/10000000000) with u9|h10
    · apply LowR27B9.block_ok s
      norm_num [LowR27B9.B,LowR27B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    have u10 := h
    · apply LowR27B10.block_ok s
      norm_num [LowR27B10.B,LowR27B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
  · apply LowR27B11.block_ok s
    norm_num [h,LowR27B11.B,LowR27B11.F,Span.Has]
  · apply LowR27B12.block_ok s
    norm_num [h,LowR27B12.B,LowR27B12.F,Span.Has]
  · apply LowR27B13.block_ok s
    norm_num [h,LowR27B13.B,LowR27B13.F,Span.Has]
  · apply LowR27B14.block_ok s
    norm_num [h,LowR27B14.B,LowR27B14.F,Span.Has]
end AllColours.Bounded
