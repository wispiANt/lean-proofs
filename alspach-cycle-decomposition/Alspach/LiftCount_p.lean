module

public import Alspach.LiftCount_zero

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
theorem cnt_p : cnt H1 x p q (p : ZMod m) j k = 2 := by
  have hd := hdeg (p : ZMod m)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
    n20⟩ := specials_ne h
  have ve := fun j => vcol_eval (m := m) h j
  unfold cnt
  rw [(ve j).2.2.1, (ve (j - 1)).2.2.1, hcolP_gen h j n7 n5, sub_self, hcolP_0 h hW,
    hcolQ_gen h j n5 n6, hQb h j n6 n8]
  rw [sub_self, if_neg hW.de] at hd
  first
  | (clear * - hk hj hd; interval_cases k <;> grind (splits := 32))
  | (clear * - hk hj hd; interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)
  | (interval_cases k <;> split_ifs at hd ⊢ <;> first | omega | contradiction)


end Count
end Degree

end Dean
end Alspach
