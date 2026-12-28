module

public import Sparse
public import LowR19B0Check
public import LowR19B1Check
public import LowR19B2Check
public import LowR19B3Check
public import LowR19B4Check
public import LowR19B5Check
public import LowR19B6Check
public import LowR19B7Check
public import LowR19B8Check
public import LowR19B9Check
public import LowR19B10Check
public import LowR19B11Check
public import LowR19B12Check
public import LowR19B13Check
public import LowR19B14Check

@[expose] public section

open TwoColours.Cells
namespace AllColours.Bounded
theorem low_rank_19 {a b : ℝ} (s : Large.Split a b) (h : Needed (a/b)) :
    UnequalScalar 19 a b := by
  rcases h with h|h|h|h|h
  · have h0 := s.lo
    rcases le_total (a/b) (13443333333/10000000000) with u0|h1
    · apply LowR19B0.block_ok s
      norm_num [LowR19B0.B,LowR19B0.F,Span.Has]
      constructor <;> linarith only [h0,u0]
    rcases le_total (a/b) (13563333333/10000000000) with u1|h2
    · apply LowR19B1.block_ok s
      norm_num [LowR19B1.B,LowR19B1.F,Span.Has]
      constructor <;> linarith only [h1,u1]
    rcases le_total (a/b) (13683333333/10000000000) with u2|h3
    · apply LowR19B2.block_ok s
      norm_num [LowR19B2.B,LowR19B2.F,Span.Has]
      constructor <;> linarith only [h2,u2]
    rcases le_total (a/b) (13813333333/10000000000) with u3|h4
    · apply LowR19B3.block_ok s
      norm_num [LowR19B3.B,LowR19B3.F,Span.Has]
      constructor <;> linarith only [h3,u3]
    rcases le_total (a/b) (13953333333/10000000000) with u4|h5
    · apply LowR19B4.block_ok s
      norm_num [LowR19B4.B,LowR19B4.F,Span.Has]
      constructor <;> linarith only [h4,u4]
    rcases le_total (a/b) (14103333333/10000000000) with u5|h6
    · apply LowR19B5.block_ok s
      norm_num [LowR19B5.B,LowR19B5.F,Span.Has]
      constructor <;> linarith only [h5,u5]
    rcases le_total (a/b) (14273333333/10000000000) with u6|h7
    · apply LowR19B6.block_ok s
      norm_num [LowR19B6.B,LowR19B6.F,Span.Has]
      constructor <;> linarith only [h6,u6]
    rcases le_total (a/b) (14443333333/10000000000) with u7|h8
    · apply LowR19B7.block_ok s
      norm_num [LowR19B7.B,LowR19B7.F,Span.Has]
      constructor <;> linarith only [h7,u7]
    rcases le_total (a/b) (14623333333/10000000000) with u8|h9
    · apply LowR19B8.block_ok s
      norm_num [LowR19B8.B,LowR19B8.F,Span.Has]
      constructor <;> linarith only [h8,u8]
    rcases le_total (a/b) (14813333333/10000000000) with u9|h10
    · apply LowR19B9.block_ok s
      norm_num [LowR19B9.B,LowR19B9.F,Span.Has]
      constructor <;> linarith only [h9,u9]
    have u10 := h
    · apply LowR19B10.block_ok s
      norm_num [LowR19B10.B,LowR19B10.F,Span.Has]
      constructor <;> linarith only [h10,u10]
  · apply LowR19B11.block_ok s
    norm_num [h,LowR19B11.B,LowR19B11.F,Span.Has]
  · apply LowR19B12.block_ok s
    norm_num [h,LowR19B12.B,LowR19B12.F,Span.Has]
  · apply LowR19B13.block_ok s
    norm_num [h,LowR19B13.B,LowR19B13.F,Span.Has]
  · apply LowR19B14.block_ok s
    norm_num [h,LowR19B14.B,LowR19B14.F,Span.Has]
end AllColours.Bounded
