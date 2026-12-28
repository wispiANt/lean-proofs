module

public import FixedProof.Packets.Proj

@[expose] public section

/-!
# Two halves of the packets

The part of degree at most one is bounded by two conditional means, each of which is a small-ball probability.
-/

open Finset LastTools

namespace Packets

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r] (I : Finset κ)

/-- letters of `ω` in `I`, of `η` outside -/
def mix (ω η : κ → Fin r) : κ → Fin r := fun k => if k ∈ I then ω k else η k

lemma mix_mix (ω η : κ → Fin r) : mix I (mix I ω η) (mix I η ω) = ω := by funext k; unfold mix; split_ifs <;> rfl

/-- both halves can be resampled together -/
def mixE : ((κ → Fin r) × (κ → Fin r)) ≃ ((κ → Fin r) × (κ → Fin r)) where
  toFun w := (mix I w.1 w.2, mix I w.2 w.1)
  invFun w := (mix I w.1 w.2, mix I w.2 w.1)
  left_inv w := Prod.ext (mix_mix I _ _) (mix_mix I _ _)
  right_inv w := Prod.ext (mix_mix I _ _) (mix_mix I _ _)

lemma um_mix (f : (κ → Fin r) → ℝ) : (um fun ω => um fun η => f (mix I ω η)) = um f := by
  have h : ∑ ω : κ → Fin r, ∑ η : κ → Fin r, f (mix I ω η) = ∑ ω : κ → Fin r, ∑ _η : κ → Fin r, f ω := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (f := fun ω (_ : κ → Fin r) => f ω)]
    exact Equiv.sum_comp (mixE I) fun w => f w.1
  have h1 : um (fun ω => um fun _η : κ → Fin r => f ω) = um f := by congr 1; funext ω; exact um_one _
  rw [← h1]
  simp only [um_eq] at h ⊢
  rw [← mul_sum, ← mul_sum, h]

/-- conditional mean given the letters in `I` -/
noncomputable def cm (f : (κ → Fin r) → ℝ) (ω : κ → Fin r) : ℝ := um fun η => f (mix I ω η)

lemma um_cm (f : (κ → Fin r) → ℝ) : um (cm I f) = um f := um_mix I f

lemma cnd_cm (f : (κ → Fin r) → ℝ) {p : κ} (hp : p ∈ I) (c : Fin r) : cnd (cm I f) p c = cnd f p c := by
  unfold cnd; congr 1
  rw [← um_mix I fun ω => if ω p = c then f ω else 0]
  congr 1; funext ω
  have : ∀ η, mix I ω η p = ω p := fun η => ite_eq_left hp
  simp only [this]
  by_cases h : ω p = c
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; exact (um_one (0 : ℝ)).symm

theorem degOne_half (f : (κ → Fin r) → ℝ) : degOne f ≤ (um fun ω => cm I f ω ^ 2) + um fun ω => cm Iᶜ f ω ^ 2 := by
  refine le_trans ?_ (add_le_add (degOne_le (cm I f)) (degOne_le (cm Iᶜ f)))
  rw [degOne_sq1, degOne_sq1, degOne_sq1, um_cm, um_cm]
  have h : sq1 f ≤ sq1 (cm I f) + sq1 (cm Iᶜ f) := by
    unfold sq1; rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg r)
    rw [← sum_add_sum_compl I fun p => ∑ j, c1 f p j ^ 2]
    have a : ∀ J : Finset κ, ∑ p ∈ J, ∑ j, c1 f p j ^ 2 ≤ ∑ p, ∑ j, c1 (cm J f) p j ^ 2 := fun J => by
      refine le_trans (le_of_eq (sum_congr rfl fun p hp => sum_congr rfl fun j _ => ?_))
        (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun p _ _ => sum_nonneg fun j _ => sq_nonneg _)
      unfold c1; rw [um_cm, cnd_cm J f hp]
    exact add_le_add (a I) (a Iᶜ)
  linarith [sq_nonneg (um f)]

/-- **Small ball** for one half -/
theorem cm_ball {Y : κ → Fin r → ℝ} (hY : ∀ k, ∑ j, Y k j = 0) {γ : ℝ} (hγ : ∀ k j, |Y k j| ≤ 2 * γ) {Δ w : ℝ} (hw : 0 < w)
    (hW : w ≤ ∑ k ∈ Iᶜ, (∑ j, Y k j ^ 2) / r) {f : (κ → Fin r) → ℝ}
    (hf : ∀ ω, |f ω| ≤ if |∑ k, Y k (ω k)| ≤ |Δ| then 1 else 0) (ω : κ → Fin r) : |cm I f ω| ≤ (|Δ| + 5 * γ) / √w := by
  set W := ∑ k ∈ Iᶜ, (∑ j, Y k j ^ 2) / r with hWd
  have W0 : 0 < W := hw.trans_le hW
  have s0 : 0 < √W := Real.sqrt_pos.2 W0
  set Z : κ → Fin r → ℝ := fun k j => if k ∈ I then 0 else Y k j / √W with hZ
  set v := ∑ k ∈ I, Y k (ω k) with hv
  have γ0 : 0 ≤ γ := by
    by_contra h; push Not at h
    have : W = 0 := by
      refine sum_eq_zero fun k _ => ?_
      have := (abs_nonneg _).trans (hγ k 0); linarith
    linarith
  have z1 : ∀ k, cmean (fun _ : Fin r => 1 / (r : ℝ)) (Z k) = 0 := fun k => by
    unfold cmean; rw [← mul_sum]; simp only [hZ]; split_ifs
    · simp
    · rw [← sum_div, hY]; simp
  have z2 : ∑ k, cmean (fun _ : Fin r => 1 / (r : ℝ)) (fun a => Z k a ^ 2) = 1 := by
    have : ∀ k, cmean (fun _ : Fin r => 1 / (r : ℝ)) (fun a => Z k a ^ 2) = if k ∈ Iᶜ then ((∑ j, Y k j ^ 2) / r) / W else 0 := fun k => by
      unfold cmean; rw [← mul_sum]; simp only [hZ, mem_compl]
      by_cases h : k ∈ I
      · simp [h]
      · simp only [h, ite_false, not_false_eq_true, ite_true, div_pow]; rw [← sum_div, Real.sq_sqrt W0.le]; ring
    simp only [this]; rw [sum_ite_mem, univ_inter, ← sum_div]; exact div_self W0.ne'
  have z3 : ∀ k a, |Z k a| ≤ 2 * γ / √W := fun k a => by
    simp only [hZ]; split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_of_pos s0]; exact div_le_div_of_nonneg_right (hγ k a) s0.le
  have sb := indep_small_ball (um_prob (ι := κ) (r := r)) z1 z2 z3 (a := (-|Δ| - v) / √W) (b := (|Δ| - v) / √W)
    (div_le_div_of_nonneg_right (by linarith [abs_nonneg Δ]) s0.le)
  have e : ∀ η : κ → Fin r, ∑ k, Y k (mix I ω η k) = v + √W * ∑ k, Z k (η k) := fun η => by
    rw [← sum_add_sum_compl I, mul_sum, ← sum_add_sum_compl I fun k => √W * Z k (η k)]
    have a1 : ∑ k ∈ I, √W * Z k (η k) = 0 := sum_eq_zero fun k hk => by simp only [hZ, hk, ite_true, mul_zero]
    rw [a1, zero_add]
    congr 1
    · exact sum_congr rfl fun k hk => by unfold mix; rw [ite_eq_left hk]
    · refine sum_congr rfl fun k hk => ?_
      have hk := mem_compl.1 hk
      unfold mix; simp only [hZ, hk, ite_false]; field_simp
  have c1 : |cm I f ω| ≤ um fun η : κ → Fin r => if (-|Δ| - v) / √W ≤ ∑ k, Z k (η k) ∧ ∑ k, Z k (η k) ≤ (|Δ| - v) / √W then 1 else 0 := by
    refine (World.um_abs _).trans (World.um_mono fun η => (hf _).trans ?_)
    rw [e η]
    by_cases h : |v + √W * ∑ k, Z k (η k)| ≤ |Δ|
    · rw [abs_le] at h
      rw [ite_eq_left (abs_le.2 h)]
      rw [ite_eq_left ⟨by rw [div_le_iff₀ s0]; linarith [h.1], by rw [le_div_iff₀ s0]; linarith [h.2]⟩]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  refine (c1.trans sb).trans ?_
  have g1 : ((|Δ| - v) / √W - (-|Δ| - v) / √W) / 2 + 2.5 * (2 * γ / √W) = (|Δ| + 5 * γ) / √W := by ring
  rw [g1]
  have := abs_nonneg Δ
  gcongr
end
end Packets
