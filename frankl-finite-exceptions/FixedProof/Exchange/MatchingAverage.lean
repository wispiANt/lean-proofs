module

public import FixedProof.Exchange.PartnerPerturb

@[expose] public section

/-! Weighted average over the independently relabelled Bernoulli matching. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {M : ℕ}

noncomputable def noiseAvg {M : ℕ} (p : ℝ)
    (g : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → ℝ) : ℝ :=
  EE (fun σ => ∑ S, wt p S * g σ S)

theorem noiseAvg_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    {f g : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → ℝ}
    (h : ∀ σ S, f σ S ≤ g σ S) : noiseAvg p f ≤ noiseAvg p g :=
  EE_mono fun σ => sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h σ S) (wt_nonneg hp hp' _)

theorem noiseAvg_const (p x : ℝ) : noiseAvg (M := M) p (fun _ _ => x) = x := by
  unfold noiseAvg
  simp only [← sum_mul, wt_sum, one_mul, EE_const]

theorem noiseAvg_add (p : ℝ) (f g : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → ℝ) :
    noiseAvg p (fun σ S => f σ S + g σ S) = noiseAvg p f + noiseAvg p g := by
  simp only [noiseAvg, mul_add, sum_add_distrib, EE_add]

theorem noiseAvg_mul (p x : ℝ) (f : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → ℝ) :
    noiseAvg p (fun σ S => x * f σ S) = x * noiseAvg p f := by
  have h (σ : Equiv.Perm (Fin M)) :
      ∑ S : Finset (Fin (M / 2)), wt p S * (x * f σ S) = x * ∑ S, wt p S * f σ S := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [noiseAvg, h, EE_mul]

theorem noiseAvg_coeff (hm : 0 < M) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (c : Fin M → ℝ) :
    noiseAvg p (fun σ S => ∑ x, (c (matching M σ S x) - c x)^2) ≤ 8 * p * (∑ x, c x^2) :=
  (EE_mono fun σ => matching_coeff_sq hm σ hp hp' c).trans_eq (EE_const _)

theorem noiseAvg_abs_of_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p t : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (ht : 0 < t)
    (g : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → Ω → ℝ) :
    noiseAvg p (fun σ A => EE (fun w => |g σ A w|)) ≤
      t + (1 / (4 * t)) * noiseAvg p (fun σ A => EE (fun w => g σ A w ^ 2)) := by
  have le (x : ℝ) : |x| ≤ t + (1 / (4 * t)) * x^2 := by
    rw [one_div_mul_eq_div]
    have e : (|x| - t) * (4 * t) ≤ x^2 := by
      nlinarith [sq_nonneg (|x| - 2 * t), sq_abs x]
    have q := (le_div_iff₀ (show 0 < 4 * t by positivity)).2 e
    linarith
  have h := noiseAvg_mono hp hp' (fun σ A => EE_mono (fun w => le (g σ A w)))
  simp only [EE_add, EE_const, EE_mul, noiseAvg_add, noiseAvg_const, noiseAvg_mul] at h
  exact h

theorem matching_score_moment {N : ℕ} (hm : 1 < M) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (P : Finset (Fin M)) (c : Fin M → ℝ) :
    noiseAvg p (fun σ S =>
      EE (fun w : Orders M N =>
        (subScore c ((P.image w.1).image (matching M σ S)) - subScore c (P.image w.1))^2)) ≤
      8 * p * ∑ x, c x^2 := by
  refine (noiseAvg_mono hp hp' (fun σ S => ?_)).trans (noiseAvg_coeff (by omega) hp hp' c)
  let d := fun x => c (matching M σ S x) - c x
  have h := perm_score P d (sum_diff_zero c (matching M σ S)) hm
  have eq : EE (fun w : Orders M N => (subScore c ((P.image w.1).image (matching M σ S)) -
      subScore c (P.image w.1))^2) = EE (fun w : Equiv.Perm (Fin M) => (subScore d (P.image w))^2) := by
    simp only [subScore_left, EE]
    rw [← univ_product_univ, expect_product]
    simp only [Fintype.expect_const, d]
  rw [eq, h]
  have m1 : (1 : ℝ) < M := by exact_mod_cast hm
  have pk : (P.card : ℝ) ≤ M := by exact_mod_cast (show P.card ≤ M by simpa using card_le_univ P)
  have ph : (P.card : ℝ) * (M - P.card) ≤ M * (M - 1) := by
    by_cases he : P.card = 0
    · rw [he, Nat.cast_zero, zero_mul]
      positivity
    · have h₁ : (1 : ℝ) ≤ P.card := by exact_mod_cast (show 1 ≤ P.card by omega)
      exact mul_le_mul pk (by linarith : (M : ℝ) - P.card ≤ M - 1) (by linarith) (by positivity)
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
    ((div_le_iff₀ (by positivity)).2 (by simpa using ph))

set_option maxHeartbeats 850000 in
theorem matching_partner_moment {N r B L : ℕ} {K E amin bmin : ℤ} {D δ γ : ℝ}
    (hr : 3 ≤ r) (hm : 1 < M) (hD : 1 ≤ D) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hA : 2 * (K + (L : ℤ)) < M) (hC : 2 * (E + (B : ℤ)) < N)
    (hApos : 0 < K + (L : ℤ))
    (hAmax : (K + (L : ℤ) : ℝ) ≤ (9 / 20 : ℝ) * M)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (ha : 0 ≤ amin) (hb : 0 ≤ bmin)
    (ha' : amin ≤ K + L) (hb' : bmin ≤ E + B)
    (gap : ((K + (L : ℤ) : ℝ) - amin) / M ≤ γ)
    (coeff : |((r : ℝ) - 1) * (K / ((M : ℝ) - (K + (L : ℤ) : ℝ))) - 1| ≤ γ)
    {I : Type*} (J : Finset I) (a b : I → ℤ)
    (box : ∀ j ∈ J, amin ≤ a j ∧ a j ≤ K + L ∧ bmin ≤ b j ∧ b j ≤ E + B)
    (i : Equiv.Perm (Fin M) → Finset (Fin (M / 2)) → Orders M N → I)
    (hi : ∀ σ S w, i σ S w ∈ J)
    (c : Fin M → ℝ) (d : Fin N → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (hq : ∑ x, c x^2 ≤ D^2)
    (T : Orders M N → ℝ)
    (hR : EE (fun w => (T w - score c d (inside K 0 w) (outside E 0 w))^2) ≤ δ * D^2) :
    let p := 1 / (2 * D^2)
    let A := K + (L : ℤ)
    let H := partnerAverage B L K E (fun w => -((r : ℝ) - 1) * T w)
    let U := fun σ S w =>
      valueAt H (a (i σ S w)) (b (i σ S w)) ((matching M σ S, 1) * w) -
      valueAt H (a (i σ S w)) (b (i σ S w)) w
    let Z := fun σ S (w : Orders M N) =>
      subScore c ((orderPrefix w.1 A).image (matching M σ S)) - subScore c (orderPrefix w.1 A)
    noiseAvg p (fun σ S => EE (fun w => (U σ S w - Z σ S w)^2)) ≤
      (r : ℝ)^2 * (24576 * δ + 3264 * γ) + 12 * γ^2 := by
  intro p A H U Z
  let C := E + (B : ℤ)
  let R := fun w => T w - score c d (inside K 0 w) (outside E 0 w)
  let Rtop := valueAt (partnerAverage B L K E R) A C
  let Q := fun σ S => ∑ x, (c (matching M σ S x) - c x)^2
  have C0 : 0 ≤ C := hb.trans hb'
  have m0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have p0 : 0 < p := by dsimp [p]; positivity
  have p1 : p ≤ 1 / 2 := by
    dsimp [p]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    nlinarith
  push_cast [A] at ⊢
  have cSq := pow_le_pow_left₀ (abs_nonneg _) coeff 2
  rw [sq_abs] at cSq
  have coeff' : 816 * (r : ℝ)^2 * ((A : ℝ) - amin) / M +
      3 * (((r : ℝ) - 1) * (K / ((M : ℝ) - (A : ℝ))) - 1)^2 ≤
      816 * (r : ℝ)^2 * γ + 3 * γ^2 := by
    rw [mul_div_assoc]
    push_cast [A]
    exact add_le_add (mul_le_mul_of_nonneg_left gap (by positivity))
      (mul_le_mul_of_nonneg_left cSq (by norm_num))
  have hpt (σ : Equiv.Perm (Fin M)) (S : Finset (Fin (M / 2))) :
      EE (fun w => (U σ S w - Z σ S w)^2) ≤
        48 * (r : ℝ)^2 * changeSq Rtop (inLabel M N (matching M σ S)) +
          (816 * (r : ℝ)^2 * γ + 3 * γ^2) * Q σ S := by
    have e := partner_perturbation hr hm hA hC hK hE ha hb ha' hb' J a b box (i σ S)
      (hi σ S) c d hc hd (matching M σ S) T
    simp only [Z, subScore_left]
    exact e.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right coeff' (sum_nonneg fun _ _ => sq_nonneg _)))
  have av := noiseAvg_mono p0.le p1 hpt
  rw [noiseAvg_add, noiseAvg_mul, noiseAvg_mul] at av
  have eh := (averaged_matching_energy hm (inLabel M N) p0.le p1 Rtop).trans
    (mul_le_mul_of_nonneg_left (terminal_residual_energy hApos C0 hAmax hC R) (by positivity))
  have eR : noiseAvg p (fun σ S => changeSq Rtop (inLabel M N (matching M σ S))) ≤ 512 * δ := by
    refine eh.trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ p * M * (1024 / (M : ℝ)))).trans_eq
      (by dsimp [p]; field_simp <;> ring)
  have eQ : noiseAvg p Q ≤ 4 := by
    exact (noiseAvg_coeff (by omega) p0.le p1 c).trans
      ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 8 * p)).trans_eq
        (by dsimp [p]; field_simp <;> norm_num))
  refine av.trans ((add_le_add (mul_le_mul_of_nonneg_left eR (by positivity))
    (mul_le_mul_of_nonneg_left eQ (by positivity))).trans_eq ?_)
  ring

end Exchange
