module

public import Sparse
public import LowR13B0Check
public import LowR13B1Check
public import LowR13B2Check
public import LowR13B3Check
public import LowR13B4Check
public import LowR13B5Check
public import LowR13B6Check
public import LowR13B7Check
public import LowR13B8Check
public import LowR13B9Check
public import LowR13B10Check
public import LowR13B11Check
public import LowR13B12Check
public import LowR13B13Check
public import LowR13B14Check
public import LowR13B15Check
public import LowR13B16Check
public import LowR13B17Check
public import LowR13B18Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_13 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 13 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13403333333/10000000000) with u0|h1
    · apply LowR13B0.block_ok s
      norm_num [LowR13B0.B,LowR13B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13473333333/10000000000) with u1|h2
    · apply LowR13B1.block_ok s
      norm_num [LowR13B1.B,LowR13B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13553333333/10000000000) with u2|h3
    · apply LowR13B2.block_ok s
      norm_num [LowR13B2.B,LowR13B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13643333333/10000000000) with u3|h4
    · apply LowR13B3.block_ok s
      norm_num [LowR13B3.B,LowR13B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13733333333/10000000000) with u4|h5
    · apply LowR13B4.block_ok s
      norm_num [LowR13B4.B,LowR13B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13833333333/10000000000) with u5|h6
    · apply LowR13B5.block_ok s
      norm_num [LowR13B5.B,LowR13B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (13943333333/10000000000) with u6|h7
    · apply LowR13B6.block_ok s
      norm_num [LowR13B6.B,LowR13B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14063333333/10000000000) with u7|h8
    · apply LowR13B7.block_ok s
      norm_num [LowR13B7.B,LowR13B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14183333333/10000000000) with u8|h9
    · apply LowR13B8.block_ok s
      norm_num [LowR13B8.B,LowR13B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14313333333/10000000000) with u9|h10
    · apply LowR13B9.block_ok s
      norm_num [LowR13B9.B,LowR13B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14453333333/10000000000) with u10|h11
    · apply LowR13B10.block_ok s
      norm_num [LowR13B10.B,LowR13B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14593333333/10000000000) with u11|h12
    · apply LowR13B11.block_ok s
      norm_num [LowR13B11.B,LowR13B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    rcases le_total (a/b) (14743333333/10000000000) with u12|h13
    · apply LowR13B12.block_ok s
      norm_num [LowR13B12.B,LowR13B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
    rcases le_total (a/b) (14903333333/10000000000) with u13|h14
    · apply LowR13B13.block_ok s
      norm_num [LowR13B13.B,LowR13B13.F,Span.Has]
      constructor <;> linarith only [h13,u13]
    have u14 := h
    · apply LowR13B14.block_ok s
      norm_num [LowR13B14.B,LowR13B14.F,Span.Has]
      constructor <;> linarith only [h14,u14]
  · apply LowR13B15.block_ok s
    norm_num [h,LowR13B15.B,LowR13B15.F,Span.Has]
  · apply LowR13B16.block_ok s
    norm_num [h,LowR13B16.B,LowR13B16.F,Span.Has]
  · apply LowR13B17.block_ok s
    norm_num [h,LowR13B17.B,LowR13B17.F,Span.Has]
  · apply LowR13B18.block_ok s
    norm_num [h,LowR13B18.B,LowR13B18.F,Span.Has]
end AllColours.Bounded
