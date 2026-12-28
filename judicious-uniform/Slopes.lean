module

public import Density

@[expose] public section

open Set MeasureTheory Filter Topology
noncomputable section
namespace TwoColours

lemma Clock.Regular.density {E : ℝ → ℝ → ℝ} (he : Clock.Regular E)
    {l p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ l) {f : ℝ → ℝ}
    (hd : ∀ v ∈ Ioo l p, HasDerivWithinAt (fun b => -E b p) (f v) (Ioi v) v) :
    Clock.Density E l p f := by
  obtain ⟨hc,ha,_⟩ := he _ hp
  have hn (v) (hv : v ∈ Ioo l p) : 0 ≤ f v := by
    have H := (hd v hv).Ici_of_Ioi.mono (Icc_subset_Ici_self : Icc v p ⊆ Ici v)
    exact H.nonneg_of_monotoneOn ((uniqueDiffOn_Icc hv.2) v ⟨le_rfl,hv.2.le⟩).accPt
      (ha.neg.mono (Icc_subset_Icc (hl.trans hv.1.le) le_rfl))
  refine ⟨?_,hn,hd⟩
  rw [IntegrableOn,← restrict_Ioc_eq_restrict_Icc]
  exact intervalIntegral.integrableOn_deriv_right_of_nonneg
    (hc.neg.mono (Icc_subset_Icc hl le_rfl)) hd hn

lemma primitive_deriv (n j : ℕ) (v : ℝ) :
    HasDerivAt (primitive n j) (v^j*(1-v)^(n-j-1)) v := by
  have hc : Continuous (fun u : ℝ => u^j*(1-u)^(n-j-1)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma excess_deriv {u : ℝ → ℝ} {v d : ℝ} (hu : HasDerivWithinAt u d (Ioi v) v)
    (ha : ∀ᶠ b in 𝓝[>] v, u b ≤ u v) (z : ℝ) :
    HasDerivWithinAt (fun b => max 0 (u b-z)) (if z < u v then d else 0) (Ioi v) v := by
  split
  next h =>
    refine (hu.sub_const z).congr_of_eventuallyEq ?_ (max_eq_right (sub_nonneg.mpr h.le))
    filter_upwards [hu.continuousWithinAt.eventually (lt_mem_nhds h)] with b hb
    exact max_eq_right (sub_nonneg.mpr (le_of_lt hb))
  next h =>
    refine (hasDerivWithinAt_const v (Ioi v) (0:ℝ)).congr_of_eventuallyEq ?_
      (max_eq_left (sub_nonpos.mpr (le_of_not_gt h)))
    exact ha.mono fun _ hb => max_eq_left (sub_nonpos.mpr (hb.trans (le_of_not_gt h)))

variable {r : ℕ} (C : Clock r)
def slope (R : ℝ → ℝ) (z : Prices) (j : ℕ) (p v dh dy : ℝ) :=
  let k := r-1-j
  let y := eta C v
  2^r * r * (1-v)^(r-1) * primitive (r-1) j y -
    W r v * (y^j * (1-y)^(k-1) * dy) +
    weight C j p * ((1-C.h v)^(k-1) * dh) *
      (1 + if z j p^k < (1-C.h v)^k then R p else 0)

lemma start_deriv (R : ℝ → ℝ) (z : Prices) (j : ℕ) (hj : j < r-1) (p : ℝ)
    {v dh dy : ℝ} (hv : v ∈ Ioo (0:ℝ) 1)
    (hh : HasDerivWithinAt C.h dh (Ioi v) v)
    (hy : HasDerivWithinAt (eta C) dy (Ioi v) v) :
    HasDerivWithinAt (fun b => -startCost C R z j b p)
      (slope C R z j p v dh dy) (Ioi v) v := by
  let k := r-1-j
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.sub_pos_of_lt hj
  have hw := (((hasDerivWithinAt_id v (Ioi v)).const_sub 1).pow r).const_mul ((2:ℝ)^r)
  have hb := hw.mul ((primitive_deriv (r-1) j (eta C v)).comp_hasDerivWithinAt v hy)
  have hu := (hh.const_sub 1).pow k
  have hd := excess_deriv hu (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv.2)] with b h1 h2
    have h1' : v < b := h1
    have h2' : b < 1 := h2
    have hx : b ∈ Icc (0:ℝ) 1 := ⟨hv.1.le.trans h1'.le,h2'.le⟩
    exact pow_le_pow_left₀ (survival_nn C hx)
      (sub_le_sub_left (C.hm (Ioo_subset_Icc_self hv) hx h1'.le) _) k) (z j p^k)
  have he := (((hu.sub_const ((1-C.h p)^k)).add (hd.const_mul (R p))).div_const k).const_mul
    (weight C j p)
  refine ((hb.sub_const (boundary C j p)).add he).neg.congr_deriv ?_
  simp only [slope,W,Function.comp_apply,Pi.pow_apply,id_eq]
  rw [show r-1-j = k from rfl]
  split <;> field_simp <;> ring


structure SmoothClock (dh dy m : ℝ → ℝ) : Prop where
  h : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt C.h (dh v) (Ioi v) v
  y : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (eta C) (dy v) (Ioi v) v
  pos : ∀ v ∈ Ioo (0:ℝ) 1, 0 < m v
  beta : ∀ v ∈ Ioo (0:ℝ) 1,
    HasDerivWithinAt (fun b => -C.β b) (m v * C.β v / v) (Ioi v) v

variable {C} {dh dy m : ℝ → ℝ} {R : ℝ → ℝ} {z : Prices}

theorem Shape.rate (h : Shape C R z) (s : SmoothClock C dh dy m)
    (j : ℕ) (hj : j < r-1) (a : ℕ) {l p : ℝ} (hl : 0 < l) (hp : p ∈ Ioo (0:ℝ) 1) :
    C.earlyRate a l p ((h.reg j hj).measure hp l) =
      (∫ v in Icc l p, 2^r * C.h v^(r-1-a) * slope C R z j p v (dh v) (dy v)) /
        (C.β l-C.β p) := by
  apply Clock.early_density _ _ _ _ hl.le
  apply (h.reg j hj).density hp hl.le
  intro v hv
  have hu : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans hv.1,hv.2.trans hp.2⟩
  exact start_deriv C R z j hj p hu (s.h _ hu) (s.y _ hu)

end TwoColours
