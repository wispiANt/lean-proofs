module

public import ActiveTail

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w v : ℝ} (P : Data r a b d w)

lemma eta_five (hw : r*w ≤ 2*b) (hv : v ∈ Ioo (0:ℝ) 1)
    (hl : -4 ≤ coord r a b v) : r*eta P.clock v ≤ 5 := by
  have hb := P.hb
  have he (x : ℝ) (hx : x ≤ a) (hx0 : x ∈ Ioo (0:ℝ) 1) (hx' : -4 ≤ coord r a b x) :
      r*eta P.clock x ≤ 5 := by
    rw [eta,show P.clock.h x = a+w/2 from (P.left hx).1,← mul_div_assoc,
      div_le_iff₀ (sub_pos.mpr hx0.2)]
    rw [coord,← mul_div_assoc,le_div_iff₀ hb] at hx'
    linarith [P.sum]
  rcases le_total v a with g|g
  · exact he v g hv hl
  apply le_trans (mul_le_mul_of_nonneg_left (P.ea (Ioo_subset_Ico_self P.ap)
    (Ioo_subset_Ico_self hv) g) (Nat.cast_nonneg _))
  exact he a le_rfl P.ap (by simp [coord])

lemma cut_lower {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hc : a/b ≤ (a/b-1)*y P.clock a x) : x ≤ P.z := by
  rw [P.y_eq hx,← mul_div_assoc,le_div_iff₀ (P.wpos hx),← P.cut_exists.choose_spec.2] at hc
  by_contra! h
  exact hc.not_gt (mul_lt_mul_of_pos_left
    (P.wm (Ioo_subset_Ico_self P.zi) (Ioo_subset_Ico_self hx) h) (div_pos P.ha P.hb))

theorem active_entropy (hr : 34 ≤ r) (hr' : r ≤ 1023) (hd : a-b/r ≤ d)
    (hw : r*w ≤ 2*b) (cut : a/b ≤ (a/b-1)*y P.clock a (a-4*b/r)) :
    P.SmallTail (Large.price P.clock) := by
  have hb := P.hb
  have ha := P.toSplit.floor
  have hu := P.toSplit.top
  have hr0 := P.rank_pos
  have hr1 : (34:ℝ) ≤ r := by exact_mod_cast hr
  have htop : a+w ≤ 3/4 := by nlinarith [P.sum,P.wp]
  have h0 : 4*b/r < a := (div_lt_iff₀ hr0).mpr (by nlinarith [P.sum])
  have hl : a-4*b/r ≤ P.z := P.cut_lower
    ⟨sub_pos.mpr h0,(sub_le_self _ (by positivity)).trans_lt P.ap.2⟩ cut
  apply P.small_entropy hr' htop
  intro v hv hz hv'
  refine ⟨P.pref_four hr hd hv (hv'.le.trans htop),P.eta_five hw hv ?_⟩
  rw [coord,← mul_div_assoc,le_div_iff₀ hb]
  have hh := (le_div_iff₀ hr0).mp (show a-v ≤ 4*b/r by linarith)
  linarith

end AllColours.Bounded.Data
