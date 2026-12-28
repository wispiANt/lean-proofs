module

public import Sparse
public import LowR12B0Check
public import LowR12B1Check
public import LowR12B2Check
public import LowR12B3Check
public import LowR12B4Check
public import LowR12B5Check
public import LowR12B6Check
public import LowR12B7Check
public import LowR12B8Check
public import LowR12B9Check
public import LowR12B10Check
public import LowR12B11Check
public import LowR12B12Check
public import LowR12B13Check
public import LowR12B14Check
public import LowR12B15Check
public import LowR12B16Check
public import LowR12B17Check
public import LowR12B18Check
public import LowR12B19Check
public import LowR12B20Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_12 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 12 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13393333333/10000000000) with u0|h1
    · apply LowR12B0.block_ok s
      norm_num [LowR12B0.B,LowR12B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13463333333/10000000000) with u1|h2
    · apply LowR12B1.block_ok s
      norm_num [LowR12B1.B,LowR12B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13533333333/10000000000) with u2|h3
    · apply LowR12B2.block_ok s
      norm_num [LowR12B2.B,LowR12B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13603333333/10000000000) with u3|h4
    · apply LowR12B3.block_ok s
      norm_num [LowR12B3.B,LowR12B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13683333333/10000000000) with u4|h5
    · apply LowR12B4.block_ok s
      norm_num [LowR12B4.B,LowR12B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13773333333/10000000000) with u5|h6
    · apply LowR12B5.block_ok s
      norm_num [LowR12B5.B,LowR12B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (13863333333/10000000000) with u6|h7
    · apply LowR12B6.block_ok s
      norm_num [LowR12B6.B,LowR12B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (13963333333/10000000000) with u7|h8
    · apply LowR12B7.block_ok s
      norm_num [LowR12B7.B,LowR12B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14063333333/10000000000) with u8|h9
    · apply LowR12B8.block_ok s
      norm_num [LowR12B8.B,LowR12B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14173333333/10000000000) with u9|h10
    · apply LowR12B9.block_ok s
      norm_num [LowR12B9.B,LowR12B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14293333333/10000000000) with u10|h11
    · apply LowR12B10.block_ok s
      norm_num [LowR12B10.B,LowR12B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14413333333/10000000000) with u11|h12
    · apply LowR12B11.block_ok s
      norm_num [LowR12B11.B,LowR12B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    rcases le_total (a/b) (14543333333/10000000000) with u12|h13
    · apply LowR12B12.block_ok s
      norm_num [LowR12B12.B,LowR12B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
    rcases le_total (a/b) (14673333333/10000000000) with u13|h14
    · apply LowR12B13.block_ok s
      norm_num [LowR12B13.B,LowR12B13.F,Span.Has]
      constructor <;> linarith only [h13,u13]
    rcases le_total (a/b) (14803333333/10000000000) with u14|h15
    · apply LowR12B14.block_ok s
      norm_num [LowR12B14.B,LowR12B14.F,Span.Has]
      constructor <;> linarith only [h14,u14]
    rcases le_total (a/b) (14943333333/10000000000) with u15|h16
    · apply LowR12B15.block_ok s
      norm_num [LowR12B15.B,LowR12B15.F,Span.Has]
      constructor <;> linarith only [h15,u15]
    have u16 := h
    · apply LowR12B16.block_ok s
      norm_num [LowR12B16.B,LowR12B16.F,Span.Has]
      constructor <;> linarith only [h16,u16]
  · apply LowR12B17.block_ok s
    norm_num [h,LowR12B17.B,LowR12B17.F,Span.Has]
  · apply LowR12B18.block_ok s
    norm_num [h,LowR12B18.B,LowR12B18.F,Span.Has]
  · apply LowR12B19.block_ok s
    norm_num [h,LowR12B19.B,LowR12B19.F,Span.Has]
  · apply LowR12B20.block_ok s
    norm_num [h,LowR12B20.B,LowR12B20.F,Span.Has]
end AllColours.Bounded
