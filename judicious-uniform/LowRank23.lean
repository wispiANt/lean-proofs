module

public import Sparse
public import LowR23B0Check
public import LowR23B1Check
public import LowR23B2Check
public import LowR23B3Check
public import LowR23B4Check
public import LowR23B5Check
public import LowR23B6Check
public import LowR23B7Check
public import LowR23B8Check
public import LowR23B9Check
public import LowR23B10Check
public import LowR23B11Check
public import LowR23B12Check
public import LowR23B13Check
public import LowR23B14Check
public import LowR23B15Check
public import LowR23B16Check
public import LowR23B17Check
public import LowR23B18Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_23 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 23 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13403333333/10000000000) with u0|h1
    · apply LowR23B0.block_ok s
      norm_num [LowR23B0.B,LowR23B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13473333333/10000000000) with u1|h2
    · apply LowR23B1.block_ok s
      norm_num [LowR23B1.B,LowR23B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13543333333/10000000000) with u2|h3
    · apply LowR23B2.block_ok s
      norm_num [LowR23B2.B,LowR23B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13623333333/10000000000) with u3|h4
    · apply LowR23B3.block_ok s
      norm_num [LowR23B3.B,LowR23B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13713333333/10000000000) with u4|h5
    · apply LowR23B4.block_ok s
      norm_num [LowR23B4.B,LowR23B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13813333333/10000000000) with u5|h6
    · apply LowR23B5.block_ok s
      norm_num [LowR23B5.B,LowR23B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (13923333333/10000000000) with u6|h7
    · apply LowR23B6.block_ok s
      norm_num [LowR23B6.B,LowR23B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14033333333/10000000000) with u7|h8
    · apply LowR23B7.block_ok s
      norm_num [LowR23B7.B,LowR23B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14153333333/10000000000) with u8|h9
    · apply LowR23B8.block_ok s
      norm_num [LowR23B8.B,LowR23B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14283333333/10000000000) with u9|h10
    · apply LowR23B9.block_ok s
      norm_num [LowR23B9.B,LowR23B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14423333333/10000000000) with u10|h11
    · apply LowR23B10.block_ok s
      norm_num [LowR23B10.B,LowR23B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14573333333/10000000000) with u11|h12
    · apply LowR23B11.block_ok s
      norm_num [LowR23B11.B,LowR23B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    rcases le_total (a/b) (14743333333/10000000000) with u12|h13
    · apply LowR23B12.block_ok s
      norm_num [LowR23B12.B,LowR23B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
    rcases le_total (a/b) (14913333333/10000000000) with u13|h14
    · apply LowR23B13.block_ok s
      norm_num [LowR23B13.B,LowR23B13.F,Span.Has]
      constructor <;> linarith only [h13,u13]
    have u14 := h
    · apply LowR23B14.block_ok s
      norm_num [LowR23B14.B,LowR23B14.F,Span.Has]
      constructor <;> linarith only [h14,u14]
  · apply LowR23B15.block_ok s
    norm_num [h,LowR23B15.B,LowR23B15.F,Span.Has]
  · apply LowR23B16.block_ok s
    norm_num [h,LowR23B16.B,LowR23B16.F,Span.Has]
  · apply LowR23B17.block_ok s
    norm_num [h,LowR23B17.B,LowR23B17.F,Span.Has]
  · apply LowR23B18.block_ok s
    norm_num [h,LowR23B18.B,LowR23B18.F,Span.Has]
end AllColours.Bounded
