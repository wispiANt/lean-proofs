module

public import DL21.Cluster

@[expose] public section

open Finset Metric
open scoped Classical Pointwise
namespace DL21

lemma thin {k n : ℕ} {X : Finset ℂ} (h : Cap X k) (hn : n ≤ X.card) :
    ∃ Z : Finset ℂ, Z.card = n ∧ Cap Z k := by
  obtain ⟨Z,hZ,hc⟩ := exists_subset_card_eq hn
  refine ⟨Z,hc,?_⟩
  intro Y hy hd
  exact h Y (hy.trans hZ) (hd.trans (div_le_div_of_nonneg_right
    (diam_mono (coe_subset.mpr hZ) X.finite_toSet.isBounded) (by norm_num)))

lemma rescale {k : ℕ} {X : Finset ℂ} (h : Cap X k) (hn : 2 ≤ X.card) :
    ∃ Z : Finset ℂ, Z.card = X.card ∧ diam (Z : Set ℂ) = 1 ∧ Cap Z k := by
  let D := diam (X : Set ℂ)
  have hp : 0 < D := diam_pos (one_lt_card_iff_nontrivial.mp hn) X.finite_toSet.isBounded
  let f : ℂ → ℂ := fun x => D⁻¹ • x
  have hf : Function.Injective f := by
    intro x y he
    have e := congrArg (fun z : ℂ => D • z) he
    simpa only [f, smul_inv_smul₀ hp.ne'] using e
  have scale (Y : Finset ℂ) :
      diam (↑(Y.image f) : Set ℂ) = D⁻¹ * diam (Y : Set ℂ) := by
    unfold f
    rw [coe_image, Set.image_smul, diam_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  refine ⟨X.image f, card_image_of_injective _ hf, ?_, ?_⟩
  · rw [scale]
    exact inv_mul_cancel₀ hp.ne'
  intro T ht hd
  obtain ⟨Y,hy,rfl⟩ := subset_image_iff.mp ht
  rw [scale, scale, mul_div_assoc] at hd
  exact card_image_le.trans (h Y hy (le_of_mul_le_mul_left hd (inv_pos.mpr hp)))

lemma best_le {X : Finset ℂ} {k : ℕ} (hu : diam (X : Set ℂ) = 1) (h : Cap X k) :
    best X ≤ k := by
  apply Finset.sup_le
  intro Y hy
  obtain ⟨hs,ha⟩ := mem_filter.mp hy
  have sub := mem_powerset.mp hs
  apply h Y sub
  rw [hu]
  apply diam_le_of_forall_dist_le (by norm_num)
  intro x hx y hy
  by_contra! hgt
  exact ha x hx y hy ⟨hgt, (dist_le_diam_of_mem X.finite_toSet.isBounded
    (sub hx) (sub hy)).trans hu.le⟩

lemma rounding (n : ℕ) : ⌈((n : ℝ)+1)/7⌉₊ = (n+7)/7 := by
  rw [Nat.ceil_eq_iff (by omega)]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    exact_mod_cast (show ((n+7)/7-1)*7 < n+1 by omega)
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n+1 ≤ (n+7)/7*7 by omega)

end DL21
