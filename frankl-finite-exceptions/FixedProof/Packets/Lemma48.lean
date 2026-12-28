module

public import FixedProof.Packets.Defs
public import FixedProof.Packets.Fin48
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Lemma 48
-/

open Finset LastTools

namespace Packets

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]

lemma mean_um (g : (ι → Fin r) → ℝ) : Mod16.mean g = um g := by
  rw [um_eq, Mod16.mean, Fintype.card_fun, Fintype.card_fin, prod_const, card_univ]; push_cast
  rw [one_div, inv_pow, div_eq_inv_mul]

lemma cond_cnd (g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : Mod16.condMean g p j = cnd g p j := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have h1 := um_single (ι := ι) p fun c : Fin r => if c = j then (1 : ℝ) else 0
  rw [sum_ite_eq' univ j fun _ => (1 : ℝ), um_eq] at h1
  simp only [mem_univ, ite_true] at h1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
  unfold Mod16.condMean cnd
  rw [um_eq, ← sum_filter]
  set K := ∏ _p : ι, 1 / (r : ℝ)
  have hc : ((univ.filter fun x : ι → Fin r => x p = j).card : ℝ) ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact one_div_ne_zero hr h1.symm
  rw [div_eq_iff hc]
  have : (r : ℝ) * (K * (univ.filter fun x : ι → Fin r => x p = j).card) = 1 := by rw [h1]; field_simp
  linear_combination (-(∑ x ∈ univ.filter fun x : ι → Fin r => x p = j, g x)) * this

/-- the norm of the projection -/
lemma P1_degOne (g : (ι → Fin r) → ℝ) : Mod16.mean (fun x => Mod16.P₁ g x ^ 2) = degOne g := by
  have h0 := sum_c1 g
  have e : ∀ x, Mod16.P₁ g x ^ 2 = um g ^ 2 + (2 * um g * (∑ p, c1 g p (x p)) + (∑ p, c1 g p (x p)) ^ 2) := fun x => by
    unfold Mod16.P₁ c1; simp only [mean_um, cond_cnd]; ring
  rw [mean_um]; simp only [e]
  rw [um_add, um_one, um_add, um_mul, um_sq_fun h0, um_sum, degOne_sq1]
  have : ∀ p, um (fun x : ι → Fin r => c1 g p (x p)) = 0 := fun p => by rw [um_single, h0 p, zero_div]
  simp only [this, sum_const_zero, mul_zero, zero_add]; rfl
end

/-- smallness needed for the grid -/
noncomputable def tau0 (r : ℕ) : ℝ := (1 / (100000 * r ^ 6 * r.factorial)) ^ 2

/-- choice of the grid -/
lemma exists_world {r : ℕ} [NeZero r] (hr : 3 ≤ r) {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Fin r → ℝ} {τ : ℝ}
    (v0 : ∀ p, ∑ j, v p j = 0) (v1 : ∑ p, ∑ j, v p j ^ 2 = r) (hτ : ∀ p j, |v p j| ≤ τ) (h0 : 0 < τ) (h1 : τ ≤ tau0 r) :
    ∃ e K : ℕ, ((2 : ℝ) ^ e)⁻¹ ≤ τ ∧ τ ≤ 2 * ((2 : ℝ) ^ e)⁻¹ ∧ τ * ((2 : ℝ) ^ K) ^ 8 ≤ 1 ∧ 1 ≤ 256 * (τ * ((2 : ℝ) ^ K) ^ 8) ∧
      100000 * r ^ 6 * r.factorial * (τ * ((2 : ℝ) ^ K) ^ 4) ≤ 1 := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  set M : ℝ := 100000 * r ^ 6 * r.factorial with hM
  have M1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ (by linarith)
    calc (1 : ℝ) ≤ 100000 * 1 * 1 := by norm_num
      _ ≤ M := by rw [hM]; gcongr
  have t1 : τ ≤ 1 := h1.trans (by unfold tau0; rw [← hM]; exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact M1))
  have ht : 1 ≤ 1 / τ := by rw [le_div_iff₀ h0]; linarith
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near ht (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, k1, k2⟩ := exists_nat_pow_near ht (by norm_num : (1 : ℝ) < 256)
  have ek : ((2 : ℝ) ^ K) ^ 8 = 256 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [le_div_iff₀ h0] at n1 k1
  rw [div_lt_iff₀ h0] at n2 k2
  have R1 : τ * ((2 : ℝ) ^ K) ^ 8 ≤ 1 := by rw [ek]; linarith
  refine ⟨n + 1, K, ?_, ?_, R1, ?_, ?_⟩
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  · rw [pow_succ, mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, ← one_div, le_div_iff₀ (by positivity)]; linarith
  · rw [ek]; rw [pow_succ] at k2; linarith
  · refine le_of_sq_le_sq ?_ zero_le_one
    have h2 : M ^ 2 * τ ≤ 1 := by
      calc _ ≤ M ^ 2 * tau0 r := by gcongr
        _ = 1 := by unfold tau0; rw [← hM]; field_simp
    have h3 : 0 ≤ τ * ((2 : ℝ) ^ K) ^ 8 := by positivity
    calc (M * (τ * ((2 : ℝ) ^ K) ^ 4)) ^ 2 = (M ^ 2 * τ) * (τ * ((2 : ℝ) ^ K) ^ 8) := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 ^ 2 := by norm_num

/-- **Lemma 48 (packet comparison).** -/
theorem lemma48.{u} (r : ℕ) (hr : 3 ≤ r) : ∃ δr : ℝ, 0 < δr ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δr → ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
    ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (v : ι → Fin r → ℝ) (τ : ℝ),
      (∀ p, ∑ j, v p j = 0) → ∑ p, (∑ j, v p j ^ 2) / r = 1 → (∀ p j, |v p j| ≤ τ) →
      ∀ A : Fin r → Set (ι → Fin r), Mod16.Tests v δ A →
        (∑ i, Mod16.mean (Mod16.diff v (A i))) / r +
            c' * ((∑ i, Mod16.mean fun x => |Mod16.diff v (A i) x| * |Mod16.score v x|) / r) ≤
          C * τ + C * ((∑ i, Mod16.mean fun x => Mod16.P₁ (Mod16.diff v (A i)) x ^ 2) / r) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have : NeZero r := ⟨by omega⟩
  have hY := World.cY_nonneg (r := r); have hM := World.cM_nonneg (r := r); have hK := World.cK_ge
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  have t0 : 0 < tau0 r := by unfold tau0; positivity
  refine ⟨1 / (r * (60 * World.cY r + 1)), by positivity, fun δ hδ hδr => ?_⟩
  set ϑ : ℝ := (r - 1) * δ with hϑ
  have ϑ0 : 0 < ϑ := mul_pos (by linarith) hδ
  have ϑδ : δ ≤ ϑ := by rw [hϑ]; nlinarith
  have ϑ2 : (60 * World.cY r + 1) * ϑ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hδr
    calc _ ≤ (60 * World.cY r + 1) * (r * δ) := by rw [hϑ]; gcongr; linarith
      _ = δ * (r * (60 * World.cY r + 1)) := by ring
      _ ≤ 1 := hδr
  have ϑ1 : ϑ ≤ 1 := by nlinarith [mul_nonneg hY ϑ0.le]
  have ϑY : 60 * World.cY r * ϑ ≤ 1 := by linarith
  set c' : ℝ := 1 / (240 * r ^ 2 * ϑ * World.cK) with hc'
  have c0 : 0 < c' := by have : 0 < World.cK := by linarith
                         positivity
  set C : ℝ := (r ^ 2 * World.cM r + |World.cX r|) / (4 / 5 * r ^ 2 * ϑ) + (1 + c') / tau0 r with hC
  have C1 : (1 + c') / tau0 r ≤ C := le_add_of_nonneg_left (by positivity)
  have C2 : (r ^ 2 * World.cM r + |World.cX r|) / (4 / 5 * r ^ 2 * ϑ) ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, c', by positivity, c0, fun ι _ _ v τ v0 v1 hτ A hA => ?_⟩
  classical
  have v1' : ∑ p, ∑ j, v p j ^ 2 = r := by rw [← sum_div, div_eq_one_iff_eq (by positivity)] at v1; exact v1
  have τ0 : 0 < τ := by
    by_contra hc
    have : ∀ p j, v p j = 0 := fun p j => abs_eq_zero.1 (le_antisymm ((hτ p j).trans (not_lt.1 hc)) (abs_nonneg _))
    simp only [this] at v1'; norm_num at v1'; linarith
  set D : Fin r → Finset (ι → Fin r) := fun i => univ.filter fun x => x ∈ A i with hD
  have mD : ∀ i x, x ∈ D i ↔ x ∈ A i := fun i x => by simp [hD]
  have low : ∀ i x, x ∈ A i → -ϑ ≤ Mod16.score v x := fun i x hx => by
    by_contra hc
    push Not at hc
    have := (hA.agree i x fun h => by linarith [h.1]).1 hx
    linarith
  have upp : ∀ i x, x ∉ A i → Mod16.score v x ≤ ϑ := fun i x hx => by
    by_contra hc
    push Not at hc
    exact hx ((hA.agree i x fun h => by linarith [h.2]).2 (by linarith))
  have dval : ∀ i x, Mod16.diff v (A i) x = ind (x ∈ A i) - ind (0 ≤ Mod16.score v x) := fun i x => by
    unfold Mod16.diff ind; simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  have d1 : ∀ i x, |Mod16.diff v (A i) x| ≤ 1 := fun i x => by rw [dval]; unfold ind; split_ifs <;> norm_num
  have dV : ∀ i x, |Mod16.diff v (A i) x| * |Mod16.score v x| ≤ 1 := fun i x => by
    by_cases hd : Mod16.diff v (A i) x = 0
    · rw [hd]; simp
    refine mul_le_one₀ (d1 i x) (abs_nonneg _) (le_trans ?_ ϑ1)
    rw [dval] at hd; unfold ind at hd
    by_cases h1 : x ∈ A i <;> by_cases h2 : 0 ≤ Mod16.score v x <;> simp [h1, h2] at hd
    · push Not at h2; rw [abs_le]; exact ⟨low i x h1, by linarith⟩
    · rw [abs_of_nonneg h2]; exact upp i x h1
  simp only [P1_degOne]
  simp only [mean_um]
  have P0 : 0 ≤ (∑ i, degOne (Mod16.diff v (A i))) / r := div_nonneg (sum_nonneg fun _ _ => degOne_nonneg _) (by positivity)
  rcases le_or_gt τ (tau0 r) with ht | ht
  · obtain ⟨e, K, w1, w2, w3, w4, w5⟩ := exists_world hr v0 v1' hτ τ0 ht
    let X : World r := ⟨ι, v, τ, e, K, hr, v0, v1', hτ, w1, w2, w3, w4, w5⟩
    have T : ∀ j, X.Test ϑ (D j) := fun j =>
      ⟨ϑ0.le, ϑ1, fun x y h hx => (mD j y).2 (hA.mono j x y h ((mD j x).1 hx)), fun x hx => low j x ((mD j x).1 hx),
        fun x hx => upp j x fun h => hx ((mD j x).2 h)⟩
    have F : X.Forbidden D := fun ⟨W, h1, h2⟩ => hA.forbidden ⟨W, h1, fun i => (mD i _).1 (h2 i)⟩
    have main := World.grid_ineq T F ϑY
    have ed : ∀ j, X.df (D j) = Mod16.diff v (A j) := fun j => by
      funext x; rw [dval]; unfold World.df World.B0
      congr 1
      · exact ind_congr (mD j x)
      · exact ind_congr (by simp only [mem_filter, mem_univ, true_and]; rfl)
    have eD : ∀ j, X.Dm (D j) = um fun x => |Mod16.diff v (A j) x| * |Mod16.score v x| := fun j => by unfold World.Dm; rw [ed]; rfl
    simp only [ed, eD] at main
    have k1 := X.h0_ge (V := 0) (by simp); have k2 := X.h0_zero_le
    set a := X.h0 0
    set SD := ∑ j, um fun x => |Mod16.diff v (A j) x| * |Mod16.score v x|
    set SO := ∑ j, degOne (Mod16.diff v (A j))
    set SU := ∑ j, um (Mod16.diff v (A j))
    have D0 : 0 ≤ SD := sum_nonneg fun _ _ => um_nonneg fun _ => by positivity
    have O0 : 0 ≤ SO := sum_nonneg fun _ _ => degOne_nonneg _
    have a0 : 0 < a := by linarith
    have hB : 0 < 4 * r ^ 2 * ϑ * a := by positivity
    have q1 : SU + c' * SD ≤ (r ^ 2 * World.cM r * SO + |World.cX r| * τ) / (4 * r ^ 2 * ϑ * a) := by
      rw [le_div_iff₀ hB]
      have q2 : c' * (4 * r ^ 2 * ϑ * a) ≤ 1 / 60 := by
        have hcK : 0 < World.cK := by linarith
        calc _ ≤ c' * (4 * r ^ 2 * ϑ * World.cK) := by gcongr
          _ = 1 / 60 := by rw [hc']; field_simp; norm_num
      have q3 := mul_le_mul_of_nonneg_right q2 D0
      have q4 : World.cX r * τ ≤ |World.cX r| * τ := by gcongr; exact le_abs_self _
      have main' : 1 / 60 * SD + 4 * r ^ 2 * ϑ * a * SU ≤ r ^ 2 * World.cM r * SO + World.cX r * τ := main
      linarith
    have q5 : (r ^ 2 * World.cM r * SO + |World.cX r| * τ) / (4 * r ^ 2 * ϑ * a) ≤ C * (SO + τ) := by
      calc _ ≤ ((r ^ 2 * World.cM r + |World.cX r|) * (SO + τ)) / (4 * r ^ 2 * ϑ * (1 / 5)) := by
            gcongr
            have z1 : 0 ≤ r ^ 2 * World.cM r * τ := by positivity
            have z2 : 0 ≤ |World.cX r| * SO := by positivity
            linarith
        _ = (r ^ 2 * World.cM r + |World.cX r|) / (4 / 5 * r ^ 2 * ϑ) * (SO + τ) := by field_simp
        _ ≤ _ := by gcongr
    have hC0 : 0 ≤ C := le_trans (by positivity) C1
    calc SU / r + c' * (SD / r) = (SU + c' * SD) / r := by ring
      _ ≤ (C * (SO + τ)) / r := by gcongr; exact q1.trans q5
      _ = C * τ / r + C * (SO / r) := by ring
      _ ≤ _ := by gcongr; exact div_le_self (by positivity) (by linarith)
  · have b1 : (∑ i, um (Mod16.diff v (A i))) / r ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine (sum_le_sum fun i _ => (World.um_mono fun x => (le_abs_self _).trans (d1 i x)).trans (um_one 1).le).trans (by simp)
    have b2 : (∑ i, um fun x => |Mod16.diff v (A i) x| * |Mod16.score v x|) / r ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine (sum_le_sum fun i _ => (World.um_mono fun x => dV i x).trans (um_one 1).le).trans (by simp)
    have hC0 : 0 ≤ C := le_trans (by positivity) C1
    have b3 : 1 + c' ≤ C * τ := by
      calc 1 + c' = (1 + c') / tau0 r * tau0 r := by field_simp
        _ ≤ C * τ := by gcongr
    have b4 := mul_le_mul_of_nonneg_left b2 c0.le
    have b5 := mul_nonneg hC0 P0
    linarith

end Packets
