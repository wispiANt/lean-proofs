module

public import Alspach.LiftCount_A

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph

section Degree
variable {m : ℕ} [NeZero m] {H1 : Finset (Sym2 (ZMod m))} {x p q : ℕ} [NeZero x]
section Count
variable (h : Hyp m x p q) (hdeg : Deg2 H1 p q) (hW : WPath H1 p q) {j : ℕ} (hj : j < x)
  {k : ℕ} (hk : k < 3)
include h
include hdeg hW hj hk

set_option maxHeartbeats 4000000 in
theorem cnt_B : cnt H1 x p q (cB m q) j k = 2 := by
  have hd := hdeg (cB m q)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
    n20⟩ := specials_ne h
  have ve := fun j => vcol_eval (m := m) h j
  unfold cnt
  rw [(ve j).2.2.2.2, (ve (j - 1)).2.2.2.2, hcolP_gen h j n20 n17, cB_sub_p h,
    hcolP_A h hW, hcolQ_gen h j n17 n19, cB_sub_q, hcolQ_q h hW]
  rw [cB_sub_p h, if_neg hW.ab, cB_sub_q, if_pos hW.cb] at hd
  first
  | (clear * - hk hj hd; interval_cases k <;> grind (splits := 32))
  | (clear * - hk hj hd; interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)
  | (interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)


end Count
end Degree

end Dean
end Alspach
