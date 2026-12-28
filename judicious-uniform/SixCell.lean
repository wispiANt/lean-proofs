module

public import SixChain
public import SixEnvelope
public import SixBox

@[expose] public section

/-! A certified affine clock segment from upper bounds for the two
charges and a constant bound on the price of all later cells. -/
open Set
noncomputable section
namespace TwoColours.Six

private lemma geometry {l w hi lo d v : ℝ} (hw : w < 1) (hlw : l < w)
    (hlo : 0 ≤ lo) (hord : lo ≤ hi) (hd : 0 < d)
    (he : d = ((w+(1-w)*lo)-(l+(1-l)*hi))/(w-l)) (hv : v ∈ Ico l w) :
    let h := l+(1-l)*hi+(v-l)*d
    h ∈ Icc (l+(1-l)*hi) (w+(1-w)*lo) ∧ y v h ∈ Icc lo hi ∧
      v ≤ h ∧ d*(1-v) ≤ 1-h := by
  intro h
  have hq := sub_pos.mpr (hv.2.trans hw)
  have ha := sub_nonneg.mpr hv.1
  have hb := sub_pos.mpr hv.2
  rw [eq_div_iff (sub_pos.mpr hlw).ne'] at he
  have hd' : d ≤ 1-hi := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hlw)
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr hord)]
  have hs : v + (1-v)*lo ≤ h := by
    unfold h
    nlinarith only [he,mul_nonneg hb.le (show 0 ≤ 1-lo-d by linarith)]
  have ht : h ≤ v + (1-v)*hi := by
    unfold h
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hd')]
  refine ⟨⟨le_add_of_nonneg_right (mul_nonneg ha hd.le),?_⟩,
    ⟨(le_div_iff₀ hq).mpr ?_,(div_le_iff₀ hq).mpr ?_⟩,
    (le_add_of_nonneg_right (mul_nonneg hq.le hlo)).trans hs,?_⟩
  · unfold h
    nlinarith only [he,mul_nonneg hb.le hd.le]
  · linarith
  · linarith
  · nlinarith only [ht,mul_le_mul_of_nonneg_right hd' hq.le]

theorem cell {A B : ℕ → ℝ} {l w hi lo d R S V a b c : ℝ}
    (hl : 0 ≤ l) (hw : w < 1) (hlw : l < w) (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    (hhi : hi ≤ 1/4) (hu : 0 < l+(1-l)*hi) (hd : 0 < d)
    (hd' : d = ((w+(1-w)*lo)-(l+(1-l)*hi))/(w-l)) (hr : 0 ≤ R) (hs : 0 ≤ S)
    (hv : V ≤ S) (hsuf : R*hi*(1-l)^2 ≤ S)
    (upper : ∀ v ∈ Ico l w, 0 < v → ∀ h ∈ Icc (l+(1-l)*hi) (w+(1-w)*lo),
      y v h ≤ hi → Upper v h d a b c)
    (price : ∀ v ∈ Ico l w, 0 < v → Cells.Price 5 (v/(1-v)) (tau v) R)
    (cost : let u := l+(1-l)*hi
            let q := 1-w
            2*c*(hi*(1+2*hi)+d*(S/q^2)) ≤ 0.36 ∧
            a*R*(hi/u)^2*(11/4) ≤ 0.12 ∧
            (∀ j < 5, chargeHi j b lo hi d q S ≤ A j) ∧
            (∀ j < 5, a/u*(R*hi)*probHi 4 j lo hi ≤ B j)) :
    Chain A B l w (l+(1-l)*hi) (w+(1-w)*lo) S V := by
  apply Chain.line (R := R) hlw hd' hv
  intro v hmem hp
  let h := l+(1-l)*hi+(v-l)*d
  obtain ⟨hh,hy,hvh,hreg⟩ := geometry hw hlw hlo hord hd hd' hmem
  have bound := upper v hmem hp h hh hy.2
  have hh0 : 0 < h := hu.trans_le hh.1
  have hq := sub_pos.mpr (hmem.2.trans hw)
  have hq0 := sub_pos.mpr hw
  have hpos := bound.pos
  have ht := (tau_mem (show v ∈ Ico (0:ℝ) 1 from
    ⟨hl.trans hmem.1,hmem.2.trans hw⟩)).1
  have ha : 0 ≤ a6 v := by unfold a6; positivity
  have hb : 0 ≤ b6 v h (growth v h d) := by unfold b6; positivity
  have hc : 0 ≤ c6 v h (growth v h d) := by
    unfold c6
    exact div_nonneg (mul_nonneg ha (le_max_of_le_left hp.le)) (by positivity)
  have hy0 : 0 ≤ y v h := hlo.trans hy.1
  have hi0 := hlo.trans hord
  have hi1 : hi ≤ 1 := by linarith
  refine ⟨⟨hvh,hd,hreg,hpos⟩,hr,hy.2.trans hhi,fun _ => price v hmem hp,?_,?_,?_,?_,?_⟩
  · apply le_trans _ hsuf
    gcongr
    · exact hy.2
    · exact hmem.1
  · apply le_trans _ cost.1
    have hc' := hc.trans bound.c
    gcongr <;> first | exact bound.c | exact hy.2 | exact hmem.2.le
  · apply le_trans _ cost.2.1
    have ha' := ha.trans bound.a
    gcongr ?_*R*(?_/?_)^2*(11/4)
    · exact bound.a
    · exact hy.2
    · exact hh.1
  · intro j hj
    exact (charge_le hj hb bound.b hlo hy.1 hy.2 hi1 hd.le hq0
      (sub_le_sub_left hmem.2.le 1) hs).trans (cost.2.2.1 j hj)
  · intro j hj
    exact (delay_le j ha bound.a hu hh.1 hr hlo hy.1 hy.2 hi1).trans (cost.2.2.2 j hj)

end TwoColours.Six
