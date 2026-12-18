module

public import ThreeWise.Filtration

@[expose] public section

-- Adapts EMC/SpectralMixed.lean, using unequal layers and different multipliers.
open Finset EMC EMC.Spec
noncomputable section
namespace ThreeWise

variable {α : Type*} [DecidableEq α] {s : Finset α} {k l a : ℕ}

omit [DecidableEq α] in
private theorem multiplier (hk : k ≤ a) (hl : l ≤ a) (hs : 2*a < s.card)
    {j : ℕ} (hj : 1 ≤ j) :
    |signed k (s.card-l) j| ≤ (a:ℝ) / (s.card-a : ℕ) := by
  rw [abs_signed]
  refine (ratio_antitone (show k ≤ s.card-l by omega) hj).trans ?_
  rw [ratio_one]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hk)
    (by exact_mod_cast Nat.sub_pos_of_lt (show a < s.card by omega))
    (by exact_mod_cast Nat.sub_le_sub_left hl s.card)

/-- The operator from rank k to rank l on the centered slice. -/
theorem contraction (hk : k ≤ a) (hl : l ≤ a) (hs : 2*a < s.card)
    (f : Finset α → ℝ) (hf : avg (layer k s) f = 0) :
    dot (layer l s) (K k s f) (K k s f) ≤
      ((a:ℝ) / (s.card-a : ℕ))^2 * dot (layer k s) f f := by
  let R := ((a:ℝ) / (s.card-a : ℕ))^2
  let T := fun g X => R * g X - K l s (K k s g) X
  have he (g h : Finset α → ℝ) :
      dot (layer k s) (T g) h = R * dot (layer k s) g h -
        dot (layer l s) (K k s h) (K k s g) := by
    unfold T
    rw [Spec.sub, scale, dotK]
  change _ ≤ R * _
  rw [← sub_nonneg, ← he]
  refine psd T ?_ ?_ f (Van.centered hf)
  · intro g h
    rw [he, he, comm _ g h, comm (layer l s)]
  intro j hj _ g hg
  let r := fun i => signed k (s.card-l) i * signed l (s.card-k) i
  have bound : r j ≤ R := by
    refine (le_abs_self _).trans ?_
    unfold r R
    rw [sq,abs_mul]
    exact mul_le_mul (multiplier hk hl hs hj) (multiplier hl hk hs hj)
      (abs_nonneg _) (by positivity)
  refine ⟨R - r j, sub_nonneg.mpr bound, hg.lead (fun i => R - r i) ?_⟩
  intro B hB hc
  have hg' := hg.applyK (l := l) (by omega)
  unfold T r
  rw [Spec.sub, scale, hg'.dotK_inc (by omega) hB hc, hg.dotK_inc (by omega) hB hc]
  ring

private theorem cs {β : Type*} (A : Finset β) (f g : β → ℝ) :
    dot A f g ^ 2 ≤ dot A f f * dot A g g := by
  rcases (Spec.nonneg A g).eq_or_lt with h | h
  · rw [comm, dot_zero A g f h.symm, ← h]
    simp
  generalize ht : dot A f g = t
  have H := Spec.nonneg A (fun X => dot A g g * f X - t * g X)
  rw [Spec.sub, scale, scale, comm A f _, comm A g (fun X => dot A g g * f X - t * g X), Spec.sub, Spec.sub,
      scale, scale, scale, scale, comm A g f, ht] at H
  apply le_of_mul_le_mul_left _ h
  linarith only [H]

private theorem variance (A F : Finset (Finset α)) (h : A.Nonempty) :
    let p := avg A (ind F)
    dot A (fun X => ind F X - p) (fun X => ind F X - p) = p * (1-p) := by
  intro p
  have hi : dot A (ind F) (ind F) = p := by
    refine avg_congr fun X _ => ?_
    simp [ind]
  have hc : dot A (fun _ => p) (ind F) = p*p := avg_mul_left _ _ _
  have hd : dot A (fun _ => p) (fun _ => p) = p*p := avg_const h _
  rw [Spec.sub, comm _ (ind F), comm _ (fun _ => p), Spec.sub, Spec.sub,
    hi, hc, hd, comm, hc]
  ring

/-- Section 5, on an arbitrary outside set s. No lifting of the smaller layer is needed. -/
theorem restricted_density (hk : k ≤ a) (hl : l ≤ a) (hs : 2*a < s.card)
    (F G : Finset (Finset α))
    (cross : ∀ X ∈ layer k s, X ∈ F → ∀ Y ∈ layer l s, Y ∈ G → ¬ Disjoint X Y) :
    let p := avg (layer k s) (ind F)
    let q := avg (layer l s) (ind G)
    p*q ≤ ((a:ℝ) / (s.card-a : ℕ))^2 * (1-p)*(1-q) := by
  intro p q
  let f := fun X => ind F X - p
  let g := fun X => ind G X - q
  have hA : (layer k s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hB : (layer l s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hf : avg (layer k s) f = 0 := by
    unfold f
    rw [avg_sub, avg_const hA, show avg (layer k s) (ind F) = p from rfl, sub_self]
  have _hg : avg (layer l s) g = 0 := by
    unfold g
    rw [avg_sub, avg_const hB, show avg (layer l s) (ind G) = q from rfl, sub_self]
  have hzero : dot (layer l s) (K k s f) (ind G) = -p*q := by
    rw [show -p*q = avg (layer l s) (fun Y => -p * ind G Y) from
      (avg_mul_left _ _ _).symm]
    refine avg_congr fun Y hY => ?_
    by_cases hy : Y ∈ G
    · have hp : (layer k (s \ Y)).Nonempty := by
        obtain ⟨h1,h2⟩ := mem_powersetCard.mp hY
        apply powersetCard_nonempty.mpr
        rw [card_sdiff_of_subset h1,h2]
        omega
      apply congrArg (fun z => z * ind G Y)
      change avg _ f = -p
      refine (avg_congr ?_).trans (avg_const hp (-p))
      intro X hX
      obtain ⟨h1,h2⟩ := mem_powersetCard.mp hX
      obtain ⟨h3,h4⟩ := subset_sdiff.mp h1
      have hx : X ∉ F := fun h => cross X (mem_powersetCard.mpr ⟨h3,h2⟩) h Y hY hy h4
      simp [f,ind,hx]
    · simp [ind,hy]
  have hm : dot (layer l s) (K k s f) g = -p*q := by
    have hq : dot (layer l s) (fun _ => q) (K k s f) = 0 := by
      unfold dot K
      rw [avg_mul_left, avg_disj_marginal s l k (by omega), hf, mul_zero]
    unfold g
    rw [comm, Spec.sub, hq, sub_zero, comm, hzero]
  have h := (cs (layer l s) (K k s f) g).trans
    (mul_le_mul_of_nonneg_right (contraction hk hl hs f hf) (Spec.nonneg _ _))
  have vf : dot (layer k s) f f = p*(1-p) := variance _ _ hA
  have vg : dot (layer l s) g g = q*(1-q) := variance _ _ hB
  rw [hm,vf,vg] at h
  have bounds (A D : Finset (Finset α)) (ha : A.Nonempty) :
      0 ≤ avg A (ind D) ∧ avg A (ind D) ≤ 1 := by
    constructor
    · exact (avg_const ha 0).symm.le.trans (avg_mono fun X _ => by unfold ind; split <;> norm_num)
    · exact (avg_mono fun X _ => show ind D X ≤ 1 by unfold ind; split <;> norm_num).trans (avg_const ha 1).le
  obtain ⟨hp,hp'⟩ : 0 ≤ p ∧ p ≤ 1 := bounds _ F hA
  obtain ⟨hq,hq'⟩ : 0 ≤ q ∧ q ≤ 1 := bounds _ G hB
  rcases (mul_nonneg hp hq).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp')) (sub_nonneg.mpr hq')
  apply le_of_mul_le_mul_left _ he
  linarith only [h]

end ThreeWise
