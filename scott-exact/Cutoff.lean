module

public import TransferCost

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace TwoColours
variable {r j : ℕ} {C : Clock r} {dh dy m R : ℝ → ℝ}
    {z : Prices} {p l c : ℝ}

def excess (C : Clock r) (R dh m : ℝ → ℝ) (j : ℕ) (p α v : ℝ) :=
  (singleD C dh m j v - α + (1+R p)*singleW C j p*singleT C dh m j v)*mu C m v

def payment (C : Clock r) (R : ℝ → ℝ) (j : ℕ) (c p : ℝ) :=
  R p * singleW C j p * (transferPrimitive r j (C.h p) - transferPrimitive r j (C.h c))

lemma cutoff_iff (hc : c ∈ Icc 0 p) (hp : p < 1)
    (hs : StrictMonoOn C.h (Icc 0 1)) (hz : z j p = 1-C.h c)
    (hj : j < r-1) {v : ℝ} (hv : v ∈ Icc 0 p) :
    z j p^(r-1-j) < (1-C.h v)^(r-1-j) ↔ v < c := by
  have h1 : c ∈ Icc (0:ℝ) 1 := ⟨hc.1,hc.2.trans hp.le⟩
  have h2 : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.le⟩
  rw [hz]
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (pow_le_pow_left₀ (survival_nn C h2)
      (sub_le_sub_left (C.hm h1 h2 h') _) _)) h
  · intro h
    exact pow_lt_pow_left₀ (sub_lt_sub_left (hs h2 h1 h) _) (survival_nn C h1) (by omega)

theorem Shape.excess_eq (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hj : j < r-1) (hl : 0 < l) (hlc : l ≤ c) (hcp : c ≤ p) (hp : p < 1)
    (hs : StrictMonoOn C.h (Icc 0 1)) (hz : z j p = 1-C.h c) (α : ℝ) :
    (∫ v in Icc l p, excess C R dh m j p α v) =
      ((r-1-1).choose j:ℝ) *
        (∫ v in Icc l p, scaleB C m 1 v * kernel C R z dh dy j p v * mu C m v) -
      α * (C.β l-C.β p) + payment C R j c p := by
  have hlp := hlc.trans hcp
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlp,hp⟩
  have hi := h.kernel_int s hj (show 1 ≤ j+1 by omega) hl hp'
  obtain ⟨hm,he⟩ := s.mass hl hlp hp
  obtain ⟨ht,_⟩ := s.transfer_integral hj hl hlp hp
  obtain ⟨_,ht'⟩ := s.transfer_integral hj (hl.trans_le hlc) hcp hp
  let u := fun v => singleT C dh m j v * mu C m v
  let A := R p * singleW C j p
  have hh : Integrable (fun v => A * (Ici c).indicator u v) (volume.restrict (Icc l p)) :=
    (ht.indicator measurableSet_Ici).const_mul A
  have eq : payment C R j c p = ∫ v in Icc l p, A * (Ici c).indicator u v := by
    rw [integral_const_mul,integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      show Ici c ∩ Icc l p = Icc c p by ext; simp; grind]
    exact congrArg (A * ·) ht'.symm
  rw [eq,← he,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hi.const_mul _) (hm.const_mul _),
    ← integral_add ((hi.const_mul _).sub' (hm.const_mul _)) hh]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hv.1,hv.2.trans_lt hp⟩
  rw [← mul_assoc _ (scaleB _ _ _ _ * _),s.single_eq hj hv']
  simp only [cutoff_iff ⟨(hl.trans_le hlc).le,hcp⟩ hp hs hz hj ⟨hv'.1.le,hv.2⟩]
  unfold excess A u
  by_cases hv'' : v < c
  · rw [ite_eq_left hv'',Set.indicator_of_notMem (show v ∉ Ici c from not_le.mpr hv'')]
    ring
  · rw [ite_eq_right hv'',Set.indicator_of_mem (show v ∈ Ici c from le_of_not_gt hv'')]
    ring


theorem Shape.paid (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hj : j < r-1) (hl : 0 < l) (hlp : l ≤ p) (hp : p < 1)
    (hs : StrictMonoOn C.h (Icc 0 1)) {α : ℝ} (hn : 0 ≤ α)
    (hm : ∀ v ∈ Ioo (0:ℝ) 1, singleM C m j v ≤ α)
    (hc : c ∈ Icc 0 p) (hz : z j p = 1-C.h c)
    (pay : ∀ u ∈ Ioo 0 c,
      (∫ v in Icc u p, excess C R dh m j p α v) ≤ payment C R j c p) :
    ((r-1-1).choose j:ℝ) * averageCost C R z dh dy m 1 j l p ≤ α := by
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlp,hp⟩
  rcases lt_or_ge l c with hlt|hge
  · have he := pay l ⟨hl,hlt⟩
    rw [h.excess_eq s hj hl hlt.le hc.2 hp hs hz] at he
    have hd := sub_pos.mpr (C.decreasing ⟨hl,hlp.trans_lt hp⟩ hp' (hlt.trans_le hc.2))
    rw [averageCost,← mul_div_assoc,div_le_iff₀ hd]
    linarith only [he]
  · refine h.pointwise s hj (by omega) hl hlp hp hn ?_
    intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans hv.1,hv.2.trans hp⟩
    rw [s.single_eq hj hv']
    have he := cutoff_iff hc hp hs hz hj (show v ∈ Icc 0 p from ⟨hv'.1.le,hv.2.le⟩)
    rw [ite_eq_right (mt he.mp (not_lt.mpr (hge.trans hv.1.le))),add_zero,one_mul]
    exact (h.ordinary s hv' hp' hv.2.le).trans (hm v hv')

end TwoColours
