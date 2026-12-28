module

public import Above

@[expose] public section

open Set TwoColours MeasureTheory
noncomputable section
namespace AllColours.Large

variable {r : ℕ} {C : Clock r} {D : Rates} {a b L : ℝ} {m : ℝ → ℝ}

/-- m is the logarithmic slope for the corrected payment, normalized by
the original beta. At E take the derivatives from the right. -/
structure Profile (C : Clock r) (D : Rates) (a b L : ℝ) (m : ℝ → ℝ) : Prop where
  flat : Flat C D a b L
  endpoint : a+b/(r*L) ≤ 67/100
  clock : ∀ v ∈ Ioo (0:ℝ) 1, C.h v = max (a+b/(r*L)) v
  smooth : D.Smooth C b
  mass : Mass C (fun v => C.β v*m v/v)
  price : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ D.H p ∧ a/b-(a/b-1)*y C a p ≤ D.H p ∧ 0 ≤ D.R p ∧
      (p < C.h p → Ceiling (r-1) (p/(1-p)) (1-C.τ p) (D.R p / C.τ p))
  tilt : ∀ p ∈ Ioo (0:ℝ) 1, potential r b D.H p ≤ y C a p
  int : ∀ j < r-1, ∀ p ∈ Ioo (0:ℝ) 1, IntegrableOn (rate C D b j p) (Icc 0 p)
  low : ∀ v ∈ Ioo (0:ℝ) 1, v < a+b/(r*L) →
    D.dh v = 0 ∧ -(1-v)*D.dη v = 1-eta C v ∧ (r:ℝ)/2 ≤ m v ∧
    ratio C D a b v ≤ 2*Real.exp (-(r * max (a-v) 0 / b)/4) ∧
    ∃ c : ℝ, (0 ≤ c ∧ c*eta C v ≤ 9/10) ∧ -(1-v)*D.dY v = c*potential r b D.H v
  high : ∀ v ∈ Ioo (0:ℝ) 1, a+b/(r*L) ≤ v →
    D.dh v = 1 ∧ D.dη v = 0 ∧ (a/b)*L/13 ≤ (1-v)*m v ∧ D.R v = 0 ∧
    ∀ p ∈ Ioo v 1, D.H p ≤ (a/b)*D.H v

namespace Profile
variable (h : Profile C D a b L m)
include h

lemma rank : 1024 ≤ r := by
  exact_mod_cast (show (1024:ℝ) ≤ r by nlinarith [h.flat.size,h.flat.sq])

lemma mul_nn {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ multiplier r b D.H p := by
  have := (h.price _ hp).1
  have := h.flat.pos
  unfold multiplier
  positivity

lemma weight_nn {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (j : ℕ) : 0 ≤ D.weight C b j p := by
  have hr := h.rank
  have := h.mul_nn hp
  have hq := sub_pos.mpr hp.2
  have he : 0 ≤ eta C p := div_nonneg (sub_nonneg.mpr (C.above p hp)) hq.le
  rw [weight_eq C D b (by omega) j hp]
  positivity

lemma regular (j : ℕ) (hj : j < r-1) : Valid (rate C D b j) := by
  refine ⟨h.int j hj,?_⟩
  intro p hp v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
  have hd : 0 ≤ D.dh v := by
    rcases lt_or_ge v (a+b/(r*L)) with hv0|hv0
    · exact (h.low _ hv' hv0).1.ge
    · exact zero_le_one.trans (h.high _ hv' hv0).1.ge
  have hr := (h.price p hp).2.2.1
  have hw := h.weight_nn hp j
  have hs := sub_nonneg.mpr ((C.hm (Ioo_subset_Icc_self hv') (by simp) hv'.2.le).trans_eq C.h1)
  apply add_nonneg (le_max_left _ _)
  unfold Rates.extra refusal
  split <;> positivity

lemma late_nn (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ r-1) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    0 ≤ D.late C b k p := by
  have hw := h.weight_nn hp k
  by_cases hz : D.R p = 0
  · simp [Rates.late,hz]
  have hs := (h.flat.data p hp hz).2.1 k (by assumption) (by assumption)
  have hr := (h.price p hp).2.2.1
  have hn := sub_nonneg.mpr ((C.hm (Ioo_subset_Icc_self hp) (by simp) hp.2.le).trans_eq C.h1)
  rw [Rates.late,hs]
  positivity

theorem scalar : UnequalScalar r a b := by
  have ha : 0 < a := by linarith [h.flat.floor]
  have hb := h.flat.pos
  have hr := h.rank
  suffices q : ∃ q, Limits C (D.cost C b) (D.late C b) q (2^r*a^r) by
    obtain ⟨q,hq⟩ := q
    exact ⟨C,D,q,h.price,h.tilt,h.smooth,hq⟩
  apply h.flat.limits h.mass h.regular h.late_nn
  intro d hd ht i hi p hp v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
  rcases lt_or_ge v (a+b/(r*L)) with hv0|hv0
  · obtain ⟨dh,de,hm,hA,c,hc,dy⟩ := h.low v hv' hv0
    have hh := (h.clock v hv').trans (max_eq_left hv0.le)
    have hx := eta_flat C a b h.flat.size (by omega) hb h.flat.sum hv' hh
    refine below hd (by omega) ha p hv' h.flat.size h.flat.sq (hh.le.trans h.endpoint) hc.1 hc.2 hm
      (by positivity) hx dh de dy ?_ hA
    have := h.mul_nn hv'
    have := (C.budget _ hv').1
    have := hv.1
    have := sub_pos.mpr hv'.2
    unfold ratio potential y
    positivity
  · obtain ⟨dh,de,hm,_,htilt⟩ := h.high v hv' hv0
    have hp0 := hv0.trans hv.2.le
    refine above hd (by omega) ha hb hp hv h.flat.size hm
      ((h.clock v hv').trans (max_eq_right hv0)) ((h.clock p hp).trans (max_eq_right hp0))
      dh de (h.high p hp hp0).2.2.2.1 (h.mul_nn hv') ?_ (h.tilt v hv')
    unfold multiplier
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (htilt p ⟨hv.2,hp.2⟩) (by positivity)

end Profile
end AllColours.Large
