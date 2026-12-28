module

public import Sparse
public import LowR11B0Check
public import LowR11B1Check
public import LowR11B2Check
public import LowR11B3Check
public import LowR11B4Check
public import LowR11B5Check
public import LowR11B6Check
public import LowR11B7Check
public import LowR11B8Check
public import LowR11B9Check
public import LowR11B10Check
public import LowR11B11Check
public import LowR11B12Check
public import LowR11B13Check
public import LowR11B14Check
public import LowR11B15Check
public import LowR11B16Check
public import LowR11B17Check
public import LowR11B18Check
public import LowR11B19Check
public import LowR11B20Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_11 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 11 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13393333333/10000000000) with u0|h1
    · apply LowR11B0.block_ok s
      norm_num [LowR11B0.B,LowR11B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13463333333/10000000000) with u1|h2
    · apply LowR11B1.block_ok s
      norm_num [LowR11B1.B,LowR11B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13533333333/10000000000) with u2|h3
    · apply LowR11B2.block_ok s
      norm_num [LowR11B2.B,LowR11B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13603333333/10000000000) with u3|h4
    · apply LowR11B3.block_ok s
      norm_num [LowR11B3.B,LowR11B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13683333333/10000000000) with u4|h5
    · apply LowR11B4.block_ok s
      norm_num [LowR11B4.B,LowR11B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (13773333333/10000000000) with u5|h6
    · apply LowR11B5.block_ok s
      norm_num [LowR11B5.B,LowR11B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (13863333333/10000000000) with u6|h7
    · apply LowR11B6.block_ok s
      norm_num [LowR11B6.B,LowR11B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (13963333333/10000000000) with u7|h8
    · apply LowR11B7.block_ok s
      norm_num [LowR11B7.B,LowR11B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14073333333/10000000000) with u8|h9
    · apply LowR11B8.block_ok s
      norm_num [LowR11B8.B,LowR11B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14193333333/10000000000) with u9|h10
    · apply LowR11B9.block_ok s
      norm_num [LowR11B9.B,LowR11B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    rcases le_total (a/b) (14313333333/10000000000) with u10|h11
    · apply LowR11B10.block_ok s
      norm_num [LowR11B10.B,LowR11B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
    rcases le_total (a/b) (14443333333/10000000000) with u11|h12
    · apply LowR11B11.block_ok s
      norm_num [LowR11B11.B,LowR11B11.F,Span.Has]
      constructor <;> linarith only [h11,u11]
    rcases le_total (a/b) (14583333333/10000000000) with u12|h13
    · apply LowR11B12.block_ok s
      norm_num [LowR11B12.B,LowR11B12.F,Span.Has]
      constructor <;> linarith only [h12,u12]
    rcases le_total (a/b) (14693333333/10000000000) with u13|h14
    · apply LowR11B13.block_ok s
      norm_num [LowR11B13.B,LowR11B13.F,Span.Has]
      constructor <;> linarith only [h13,u13]
    rcases le_total (a/b) (14813333333/10000000000) with u14|h15
    · apply LowR11B14.block_ok s
      norm_num [LowR11B14.B,LowR11B14.F,Span.Has]
      constructor <;> linarith only [h14,u14]
    rcases le_total (a/b) (14933333333/10000000000) with u15|h16
    · apply LowR11B15.block_ok s
      norm_num [LowR11B15.B,LowR11B15.F,Span.Has]
      constructor <;> linarith only [h15,u15]
    have u16 := h
    · apply LowR11B16.block_ok s
      norm_num [LowR11B16.B,LowR11B16.F,Span.Has]
      constructor <;> linarith only [h16,u16]
  · apply LowR11B17.block_ok s
    norm_num [h,LowR11B17.B,LowR11B17.F,Span.Has]
  · apply LowR11B18.block_ok s
    norm_num [h,LowR11B18.B,LowR11B18.F,Span.Has]
  · apply LowR11B19.block_ok s
    norm_num [h,LowR11B19.B,LowR11B19.F,Span.Has]
  · apply LowR11B20.block_ok s
    norm_num [h,LowR11B20.B,LowR11B20.F,Span.Has]
end AllColours.Bounded
