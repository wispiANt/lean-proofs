module

public import Sparse
public import LowR10B0Check
public import LowR10B1Check
public import LowR10B2Check
public import LowR10B3Check
public import LowR10B4Check
public import LowR10B5Check
public import LowR10B6Check
public import LowR10B7Check
public import LowR10B8Check
public import LowR10B9Check
public import LowR10B10Check
public import LowR10B11Check
public import LowR10B12Check
public import LowR10B13Check
public import LowR10B14Check
public import LowR10B15Check
public import LowR10B16Check
public import LowR10B17Check
public import LowR10B18Check
public import LowR10B19Check
public import LowR10B20Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_10 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 10 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13403333333/10000000000) with u0|h1
    · apply LowR10B0.block_ok s
      norm_num [LowR10B0.B,LowR10B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13473333333/10000000000) with u1|h2
    · apply LowR10B1.block_ok s
      norm_num [LowR10B1.B,LowR10B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13553333333/10000000000) with u2|h3
    · apply LowR10B2.block_ok s
      norm_num [LowR10B2.B,LowR10B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13633333333/10000000000) with u3|h4
    · apply LowR10B3.block_ok s
      norm_num [LowR10B3.B,LowR10B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13723333333/10000000000) with u4|h5
    · apply LowR10B4.block_ok s
      norm_num [LowR10B4.B,LowR10B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13823333333/10000000000) with u5|h6
    · apply LowR10B5.block_ok s
      norm_num [LowR10B5.B,LowR10B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (13923333333/10000000000) with u6|h7
    · apply LowR10B6.block_ok s
      norm_num [LowR10B6.B,LowR10B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14033333333/10000000000) with u7|h8
    · apply LowR10B7.block_ok s
      norm_num [LowR10B7.B,LowR10B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14143333333/10000000000) with u8|h9
    · apply LowR10B8.block_ok s
      norm_num [LowR10B8.B,LowR10B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14263333333/10000000000) with u9|h10
    · apply LowR10B9.block_ok s
      norm_num [LowR10B9.B,LowR10B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14393333333/10000000000) with u10|h11
    · apply LowR10B10.block_ok s
      norm_num [LowR10B10.B,LowR10B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14523333333/10000000000) with u11|h12
    · apply LowR10B11.block_ok s
      norm_num [LowR10B11.B,LowR10B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    rcases le_total (a/b) (14643333333/10000000000) with u12|h13
    · apply LowR10B12.block_ok s
      norm_num [LowR10B12.B,LowR10B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
    rcases le_total (a/b) (14753333333/10000000000) with u13|h14
    · apply LowR10B13.block_ok s
      norm_num [LowR10B13.B,LowR10B13.F,Span.Has]
      constructor <;> linarith only [h13,u13]
    rcases le_total (a/b) (14873333333/10000000000) with u14|h15
    · apply LowR10B14.block_ok s
      norm_num [LowR10B14.B,LowR10B14.F,Span.Has]
      constructor <;> linarith only [h14,u14]
    rcases le_total (a/b) (14993333333/10000000000) with u15|h16
    · apply LowR10B15.block_ok s
      norm_num [LowR10B15.B,LowR10B15.F,Span.Has]
      constructor <;> linarith only [h15,u15]
    have u16 := h
    · apply LowR10B16.block_ok s
      norm_num [LowR10B16.B,LowR10B16.F,Span.Has]
      constructor <;> linarith only [h16,u16]
  · apply LowR10B17.block_ok s
    norm_num [h,LowR10B17.B,LowR10B17.F,Span.Has]
  · apply LowR10B18.block_ok s
    norm_num [h,LowR10B18.B,LowR10B18.F,Span.Has]
  · apply LowR10B19.block_ok s
    norm_num [h,LowR10B19.B,LowR10B19.F,Span.Has]
  · apply LowR10B20.block_ok s
    norm_num [h,LowR10B20.B,LowR10B20.F,Span.Has]
end AllColours.Bounded
