module

public import Sparse
public import LowR20B0Check
public import LowR20B1Check
public import LowR20B2Check
public import LowR20B3Check
public import LowR20B4Check
public import LowR20B5Check
public import LowR20B6Check
public import LowR20B7Check
public import LowR20B8Check
public import LowR20B9Check
public import LowR20B10Check
public import LowR20B11Check
public import LowR20B12Check
public import LowR20B13Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_20 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 20 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13453333333/10000000000) with u0|h1
    · apply LowR20B0.block_ok s
      norm_num [LowR20B0.B,LowR20B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13593333333/10000000000) with u1|h2
    · apply LowR20B1.block_ok s
      norm_num [LowR20B1.B,LowR20B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13743333333/10000000000) with u2|h3
    · apply LowR20B2.block_ok s
      norm_num [LowR20B2.B,LowR20B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13903333333/10000000000) with u3|h4
    · apply LowR20B3.block_ok s
      norm_num [LowR20B3.B,LowR20B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (14083333333/10000000000) with u4|h5
    · apply LowR20B4.block_ok s
      norm_num [LowR20B4.B,LowR20B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14283333333/10000000000) with u5|h6
    · apply LowR20B5.block_ok s
      norm_num [LowR20B5.B,LowR20B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14493333333/10000000000) with u6|h7
    · apply LowR20B6.block_ok s
      norm_num [LowR20B6.B,LowR20B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14713333333/10000000000) with u7|h8
    · apply LowR20B7.block_ok s
      norm_num [LowR20B7.B,LowR20B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14953333333/10000000000) with u8|h9
    · apply LowR20B8.block_ok s
      norm_num [LowR20B8.B,LowR20B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    have u9 := h
    · apply LowR20B9.block_ok s
      norm_num [LowR20B9.B,LowR20B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
  · apply LowR20B10.block_ok s
    norm_num [h,LowR20B10.B,LowR20B10.F,Span.Has]
  · apply LowR20B11.block_ok s
    norm_num [h,LowR20B11.B,LowR20B11.F,Span.Has]
  · apply LowR20B12.block_ok s
    norm_num [h,LowR20B12.B,LowR20B12.F,Span.Has]
  · apply LowR20B13.block_ok s
    norm_num [h,LowR20B13.B,LowR20B13.F,Span.Has]
end AllColours.Bounded
