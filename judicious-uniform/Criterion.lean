module

public import Round

@[expose] public section

open Finset Function
noncomputable section
namespace TwoColours

lemma Ceiling.transport_bound {n : ℕ} {ρ f g K : ℝ} (h : Ceiling n ρ f K)
    (hρ : 0 < ρ) (hf : 0 ≤ f) (hfg : f ≤ g) (hk : 0 ≤ K) :
    Ceiling n ρ g (K / (1+(g-f)*K)) := by
  intro s t M hs hs' ht ht' hm hm' w u X α ha
  · have hw : 1 < w := by unfold w; nlinarith
    have hw0 : 0 < w := by linarith
    have hu : 0 < u := sub_pos.mpr ht'
    have hu' : u < 1 := by unfold u; nlinarith
    have hv : 0 < 1-1/w^(n+1) := sub_pos.mpr
      ((div_lt_iff₀ (by positivity : 0 < w^(n+1))).mpr
        (by simpa using one_lt_pow₀ hw (Nat.succ_ne_zero n)))
    have h1 : 0 < 1/u-1 := sub_pos.mpr ((lt_div_iff₀ hu).mpr (by linarith))
    have h2 : 0 ≤ 1-u^n := sub_nonneg.mpr (pow_le_one₀ hu.le hu'.le)
    have h3 : 0 ≤ 1-(1-s)^n := sub_nonneg.mpr (pow_le_one₀
      (sub_nonneg.mpr hs'.le) (sub_le_self _ hs.le))
    have h4 : 0 < 1-s := sub_pos.mpr hs'
    exact transport hv (by positivity) (by unfold X; positivity) ha hfg hk
      (h s t M hs hs' ht ht' hm hm' (hfg.trans_lt ha))

variable {V : Type} [DecidableEq V] {x : V → ℝ}

omit [DecidableEq V] in
lemma integral_of_not_frac (hx : valid x) (i : V) (hi : ¬ frac x i) :
    x i = 0 ∨ x i = 1 := by
  obtain ⟨h1,h2⟩ := hx i
  unfold frac at hi
  by_cases h : 0 < x i
  · exact Or.inr (h2.antisymm (le_of_not_gt (fun h' => hi ⟨h,h'⟩)))
  · exact Or.inl (le_antisymm (le_of_not_gt h) h1)

theorem criterion [Fintype V] {r n : ℕ} {T : Family V} {w z : Finset V → ℝ} {p K : ℝ}
    (hn : 0 < n) (hr : r ≤ n+1) (ht : ∀ S ∈ T, S.card < r)
    (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hk : 0 ≤ K)
    (hf : red r T w p x ≤ 1)
    (hK : Ceiling n (p/(1-p)) (1-red r T w p x) K)
    (hpay : blu r T z p x + K * cov r T w z x p ≤ 1) :
    ∃ (y : V → ℝ) (q : ℝ), (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ i, ¬ frac x i → y i = x i) ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
      red r T w q y ≤ 1 ∧ blu r T z q y ≤ 1 := by
  have hpc : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.le⟩
  have h0 : 0 ≤ potential r T w z p K (red r T w p x) x := by
    simp only [potential,sub_self,mul_zero,add_zero,one_mul]
    linarith only [hpay]
  obtain ⟨b,hb,hR,hP,fix,one⟩ := reduce_fractional hw hz hx hpc hk le_rfl h0
  have hB := feasible_blue hw hz hb hpc hk hR hP
  by_cases h : ∃ i, frac b i
  · obtain ⟨i,hi⟩ := h
    let f := 1-red r T w p x
    let g := 1-red r T w p b
    have hfg : f ≤ g := sub_le_sub_left hR _
    have hf0 : 0 ≤ f := sub_nonneg.mpr hf
    have hd : 0 < 1+(g-f)*K :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr hfg) hk)
    have hC := hK.transport_bound (div_pos hp.1 (sub_pos.mpr hp.2)) hf0 hfg hk
    have pay : K / (1+(g-f)*K) * cov r T w z b p ≤ 1-blu r T z p b := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hd]
      unfold potential at hP
      unfold f g
      linarith only [hP]
    obtain ⟨t,q,ht',hq,h1,h2⟩ := one_hub i hn hr ht hw hz hb hi hp
      (hf0.trans hfg) (sub_nonneg.mpr hB) (sub_sub_cancel _ _).symm
      (sub_sub_cancel _ _).symm (div_nonneg hk hd.le) hC pay
    refine ⟨update b i t,q,?_,?_,hq,h1,h2⟩
    · intro j
      by_cases hj : j = i
      · simpa [hj] using ht'
      rw [update_of_ne hj]
      exact integral_of_not_frac hb j (fun h => hj (one j i h hi))
    · intro j hj
      have hji : j ≠ i := by
        rintro rfl
        apply hj
        unfold frac at *
        rwa [← fix j hj]
      rw [update_of_ne hji,fix j hj]
  · exact ⟨b,p,fun i => integral_of_not_frac hb i (fun hi => h ⟨i,hi⟩),
      fix,hpc,hR.trans hf,hB⟩

end TwoColours
