module

public import Alspach.KS34CaseBT25a
public import Alspach.KS34CaseBT25b
public import Alspach.KS34CaseBT25c
public import Alspach.KS34CaseBT25d

@[expose] public section

/-! # KS34: Table 25 dispatcher, `11 ≤ t ≤ 52`. -/

namespace Alspach
namespace KS34

theorem tab25 {n t : ℕ} [NeZero n] (h1 : 11 ≤ t) (h2 : t ≤ 52) (hn : 2 * (3 * t + 6) < n) :
    PB3 n t := by
  interval_cases t
  · exact t25_11 (by omega)
  · exact t25_12 (by omega)
  · exact t25_13 (by omega)
  · exact t25_14 (by omega)
  · exact t25_15 (by omega)
  · exact t25_16 (by omega)
  · exact t25_17 (by omega)
  · exact t25_18 (by omega)
  · exact t25_19 (by omega)
  · exact t25_20 (by omega)
  · exact t25_21 (by omega)
  · exact t25_22 (by omega)
  · exact t25_23 (by omega)
  · exact t25_24 (by omega)
  · exact t25_25 (by omega)
  · exact t25_26 (by omega)
  · exact t25_27 (by omega)
  · exact t25_28 (by omega)
  · exact t25_29 (by omega)
  · exact t25_30 (by omega)
  · exact t25_31 (by omega)
  · exact t25_32 (by omega)
  · exact t25_33 (by omega)
  · exact t25_34 (by omega)
  · exact t25_35 (by omega)
  · exact t25_36 (by omega)
  · exact t25_37 (by omega)
  · exact t25_38 (by omega)
  · exact t25_39 (by omega)
  · exact t25_40 (by omega)
  · exact t25_41 (by omega)
  · exact t25_42 (by omega)
  · exact t25_43 (by omega)
  · exact t25_44 (by omega)
  · exact t25_45 (by omega)
  · exact t25_46 (by omega)
  · exact t25_47 (by omega)
  · exact t25_48 (by omega)
  · exact t25_49 (by omega)
  · exact t25_50 (by omega)
  · exact t25_51 (by omega)
  · exact t25_52 (by omega)

end KS34
end Alspach
