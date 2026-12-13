module

public import Alspach.LiftDegreeDefs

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
theorem cnt_q : cnt H1 x p q (q : ZMod m) j k = 2 := by
  have hd := hdeg (q : ZMod m)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
    n20⟩ := specials_ne h
  have ve := fun j => vcol_eval (m := m) h j
  unfold cnt
  rw [(ve j).1, (ve (j - 1)).1, hcolP_gen h j n11 n9, hPb h j n12 n10, hcolQ_q h hW,
    sub_self, hcolQ_0 h hW]
  rw [q_add_q, if_pos hW.cb, sub_self, if_pos hW.dc] at hd
  first
  | (clear * - hk hj hd; interval_cases k <;> grind (splits := 32))
  | (clear * - hk hj hd; interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)
  | (interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)


end Count
end Degree

end Dean
end Alspach
