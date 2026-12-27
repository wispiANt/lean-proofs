module
public import OneEighth.Expect

@[expose] public section
/-! Families close to a subcube of codimension three: the tail of the first level, through the
fourth moment of a sign form. -/
namespace FangHuang
open Finset
variable {n : ℕ}

theorem sum_mul_chi_zero (i : Fin n) (g : Vertex n → ℝ) (hg : ∀ x, g (toggle i x) = g x) :
    ∑ x, g x * chi {i} x = 0 := by
  have := sum_toggle i (fun x => g x * chi {i} x)
  have e (x : Vertex n) : g (toggle i x) * chi {i} (toggle i x) = -(g x * chi {i} x) := by
    rw [hg, chi_single, chi_single, toggle_self]; cases x i <;> simp
  simp_rw [e, sum_neg_distrib] at this
  linarith

theorem moments (b : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ x : Vertex n, (∑ i ∈ S, b i * chi {i} x)^2 = 2^n * ∑ i ∈ S, b i^2 ∧
    ∑ x : Vertex n, (∑ i ∈ S, b i * chi {i} x)^4 ≤ 3 * 2^n * (∑ i ∈ S, b i^2)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    obtain ⟨h2, h4⟩ := ih
    let L : Vertex n → ℝ := fun x => ∑ j ∈ S, b j * chi {j} x
    have hL (x) : L (toggle i x) = L x := by
      refine sum_congr rfl fun j hj => ?_
      rw [chi_toggle]; simp; rintro rfl; exact hi hj
    have z1 := sum_mul_chi_zero i (fun x => L x) hL
    have z3 := sum_mul_chi_zero i (fun x => L x ^ 3) (fun x => by rw [hL])
    have sq1 (x : Vertex n) : chi {i} x ^ 2 = 1 := chi_sq _ _
    have c1 : ∑ _x : Vertex n, (1 : ℝ) = 2^n := by simp
    change ∑ x, L x ^ 2 = _ at h2
    change ∑ x, L x ^ 4 ≤ _ at h4
    simp_rw [sum_insert hi]
    change (∑ x, (b i * chi {i} x + L x)^2 = _) ∧ (∑ x, (b i * chi {i} x + L x)^4 ≤ _)
    have e2 (x : Vertex n) : (b i * chi {i} x + L x)^2 =
        L x ^ 2 + 2 * b i * (L x * chi {i} x) + b i^2 * 1 := by
      linear_combination (b i ^ 2) * sq1 x
    have e4 (x : Vertex n) : (b i * chi {i} x + L x)^4 =
        L x ^ 4 + 4 * b i * (L x ^ 3 * chi {i} x) + 6 * b i^2 * L x^2 +
          4 * b i^3 * (L x * chi {i} x) + b i^4 * 1 := by
      linear_combination (6 * b i^2 * L x^2 + 4 * b i^3 * L x * chi {i} x +
        b i^4 * (chi {i} x^2 + 1)) * sq1 x
    simp_rw [e2, e4, sum_add_distrib, ← mul_sum, z1, z3, c1, h2]
    constructor
    · ring
    · have : (0 : ℝ) < 2^n := by positivity
      nlinarith [mul_nonneg this.le (sq_nonneg (b i^2))]

theorem quartic_bound {c : ℝ} (hc : 0 < c) (L : ℝ) : |L| ≤ c + 27/256 * L^4 / c^3 := by
  have h4 : L^4 = |L|^4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  rw [h4]
  set z := |L|
  have hz : 0 ≤ z := abs_nonneg _
  have : c + 27/256 * z^4 / c^3 - z = (3*z - 4*c)^2 * (3*z^2 + 8*z*c + 16*c^2) / (256*c^3) := by
    field_simp; ring
  have : 0 ≤ c + 27/256 * z^4 / c^3 - z := by rw [this]; positivity
  linarith

/-- The subcube with the coordinates in `Q` equal to zero. -/
def zeroCube (Q : Finset (Fin n)) : Finset (Vertex n) := univ.filter fun x => ∀ i ∈ Q, x i = false

theorem mem_zeroCube (Q : Finset (Fin n)) (x : Vertex n) :
    x ∈ zeroCube Q ↔ ∀ i : Q, x i.val = (fun _ => false : Q → Bool) i := by
  simp [zeroCube]

theorem sum_zeroCube (Q s : Finset (Fin n)) (hs : ¬ s ⊆ Q) : ∑ x ∈ zeroCube Q, chi s x = 0 := by
  have := mass_zero (zeroCube Q) Q _ (mem_zeroCube Q) s hs
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

section
variable (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 8 * F.card) (Q : Finset (Fin n))
  (hQ : Q.card = 3)
include hF hQ

omit hQ in
theorem pos_card : (0 : ℝ) < F.card := by
  have : (0 : ℝ) < 2^n := by positivity
  linarith

theorem card_zeroCube : (zeroCube Q).card = F.card := by
  have h := cube_card (zeroCube Q) Q _ (mem_zeroCube Q)
  have hn : Q.card ≤ n := by simpa using card_le_univ Q
  have : (2 : ℝ)^n = 8 * 2^(n - 3) := by
    conv_lhs => rw [show n = 3 + (n-3) by omega, pow_add]
    norm_num
  rw [h, hQ]
  have : ((2^(n-3) : ℕ) : ℝ) = F.card := by push_cast; linarith
  exact_mod_cast this

/-- Few vertices lie outside the subcube. -/
theorem outside_card :
    ((F \ zeroCube Q).card : ℝ) ≤ F.card * (3 - ∑ i ∈ Q, coe F {i}) / 2 := by
  have h0 := pos_card F hF
  have e : F.card * (3 - ∑ i ∈ Q, coe F {i}) = ∑ x ∈ F, ∑ i ∈ Q, (1 - chi {i} x) := by
    have (i : Fin n) : F.card * coe F {i} = ∑ x ∈ F, chi {i} x := by unfold coe; field_simp
    simp_rw [sum_sub_distrib, mul_sub, mul_sum, this]
    rw [sum_comm (s := F) (t := Q)]
    simp [hQ, mul_comm]
    exact sum_comm
  rw [e]
  have nn (x : Vertex n) (i : Fin n) : 0 ≤ 1 - chi {i} x := by
    rw [chi_single]; split <;> norm_num
  have : ((F \ zeroCube Q).card : ℝ) * 2 ≤ ∑ x ∈ F, ∑ i ∈ Q, (1 - chi {i} x) := by
    calc _ = ∑ _x ∈ F \ zeroCube Q, (2 : ℝ) := by simp
      _ ≤ ∑ x ∈ F \ zeroCube Q, ∑ i ∈ Q, (1 - chi {i} x) := by
          refine sum_le_sum fun x hx => ?_
          have hx := (mem_sdiff.mp hx).2
          simp only [zeroCube, mem_filter, mem_univ, true_and, not_forall] at hx
          obtain ⟨i, hi, hxi⟩ := hx
          have hxi : x i = true := by simpa using hxi
          refine le_trans ?_ (single_le_sum (fun i _ => nn x i) hi)
          rw [chi_single, hxi]; norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
          fun x _ _ => sum_nonneg fun i _ => nn x i
  linarith

omit hF hQ in
theorem sum_le_diff (g : Vertex n → ℝ) (hg : ∑ x ∈ zeroCube Q, g x = 0) :
    |∑ x ∈ F, g x| ≤ ∑ x ∈ (F \ zeroCube Q) ∪ (zeroCube Q \ F), |g x| := by
  have h1 := sum_sdiff_sub_sum_sdiff (s₁ := F) (s₂ := zeroCube Q) (f := g)
  rw [hg, zero_sub] at h1
  rw [← abs_neg, ← h1, sum_union (disjoint_sdiff_sdiff), add_comm]
  refine (abs_sub _ _).trans ?_
  exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)

theorem diff_card :
    (((F \ zeroCube Q) ∪ (zeroCube Q \ F)).card : ℝ) ≤ F.card * (3 - ∑ i ∈ Q, coe F {i}) := by
  have h := outside_card F hF Q hQ
  have e : (zeroCube Q \ F).card = (F \ zeroCube Q).card :=
    (card_sdiff_comm (card_zeroCube F hF Q hQ).symm).symm
  rw [card_union_of_disjoint disjoint_sdiff_sdiff, e]
  push_cast; linarith

/-- Characters that leave the three coordinates have small average. -/
theorem abs_coe_near (s : Finset (Fin n)) (hs : ¬ s ⊆ Q) :
    |coe F s| ≤ 3 - ∑ i ∈ Q, coe F {i} := by
  have h0 := pos_card F hF
  have h := sum_le_diff F Q (chi s) (sum_zeroCube Q s hs)
  simp_rw [abs_chi, sum_const, nsmul_eq_mul, mul_one] at h
  unfold coe
  rw [abs_div, Nat.abs_cast, div_le_iff₀ h0, mul_comm]
  exact h.trans (diff_card F hF Q hQ)

theorem triple_ge (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hQe : Q = {i,j,k}) :
    ∑ i ∈ Q, coe F {i} - 2 ≤ coe F Q := by
  have h0 := pos_card F hF
  subst hQe
  rw [sum_insert (by simp [hij, hik]), sum_pair hjk]
  unfold coe
  rw [← add_div, ← add_div, sub_le_iff_le_add, ← sub_le_iff_le_add', div_sub_div_same, div_le_iff₀ h0]
  have : ∑ x ∈ F, (chi {i} x + (chi {j} x + chi {k} x) - chi {i,j,k} x) ≤ ∑ _x ∈ F, (2 : ℝ) := by
    refine sum_le_sum fun x _ => ?_
    have e : chi {i,j,k} x = chi {i} x * (chi {j} x * chi {k} x) := by
      unfold chi
      rw [prod_insert (by simp [hij, hik]), prod_pair hjk]; simp
    rw [e, chi_single, chi_single, chi_single]
    cases x i <;> cases x j <;> cases x k <;> norm_num
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at this
  linarith

/-- The tail of the first level is small. -/
theorem tail_bound (hs : 3 - ∑ i ∈ Q, coe F {i} ≤ 1/10) :
    ∑ i ∈ Qᶜ, coe F {i}^2 ≤ 31/20 * (3 - ∑ i ∈ Q, coe F {i}) := by
  have h0 := pos_card F hF
  set s := 3 - ∑ i ∈ Q, coe F {i} with hsdef
  set T := ∑ i ∈ Qᶜ, coe F {i}^2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hD := diff_card F hF Q hQ
  rw [← hsdef] at hD
  have hs0 : 0 ≤ s := by
    have : 0 ≤ F.card * s := (Nat.cast_nonneg _).trans hD
    exact nonneg_of_mul_nonneg_right this h0
  let L : Vertex n → ℝ := fun x => ∑ i ∈ Qᶜ, coe F {i} * chi {i} x
  have hLC : ∑ x ∈ zeroCube Q, L x = 0 := by
    simp only [L]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum, sum_zeroCube Q {i} (by simpa using hi), mul_zero]
  have hLF : ∑ x ∈ F, L x = F.card * T := by
    simp only [L]
    rw [sum_comm, hT, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]; unfold coe; field_simp
  have key := sum_le_diff F Q L hLC
  rw [hLF, abs_of_nonneg (by positivity)] at key
  have m4 := (moments (fun i => coe F {i}) Qᶜ).2
  change ∑ x, L x ^ 4 ≤ 3 * 2^n * T^2 at m4
  set D := (F \ zeroCube Q) ∪ (zeroCube Q \ F)
  have main (c : ℝ) (hc : 0 < c) : T ≤ c * s + 81/32 * T^2 / c^3 := by
    have : F.card * T ≤ F.card * (c * s + 81/32 * T^2 / c^3) := by
      calc _ ≤ ∑ x ∈ D, |L x| := key
        _ ≤ ∑ x ∈ D, (c + 27/256 * L x^4 / c^3) := sum_le_sum fun x _ => quartic_bound hc _
        _ = D.card * c + 27/256 / c^3 * ∑ x ∈ D, L x^4 := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
            congr 1; exact sum_congr rfl fun _ _ => by ring
        _ ≤ (F.card * s) * c + 27/256 / c^3 * (3 * 2^n * T^2) := by
            gcongr
            exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun x _ _ => by positivity).trans m4
        _ = _ := by rw [hF]; ring
    exact le_of_mul_le_mul_left this h0
  rcases hT0.eq_or_lt with h | hTp
  · rw [← h]; positivity
  have hsp : 0 < s := by
    rcases hs0.eq_or_lt with h | h
    · exfalso
      have := main (3 * (1 + T)) (by positivity)
      rw [← h, mul_zero, zero_add, le_div_iff₀ (by positivity)] at this
      have h2 : (3 * (1 + T))^3 ≤ 81/32 * T := by
        refine le_of_mul_le_mul_left ?_ hTp
        linarith
      nlinarith [mul_nonneg hT0 hT0, mul_nonneg hT0 (mul_nonneg hT0 hT0)]
    · exact h
  let r := √(T/s)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 * s = T := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have h := main (14/15 * r) (by positivity)
  have e : 14/15 * r * s + 81/32 * T^2 / (14/15*r)^3 =
      r * s * (14/15 + 81/32 * (15/14)^3 * s) := by
    rw [← hr2]; field_simp
  rw [e, ← hr2] at h
  have h1 : r ≤ 14/15 + 81/32 * (15/14)^3 * s := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hr hsp)
    linarith
  have h2 : r ≤ 1.2447 := by norm_num at h1 ⊢; linarith
  rw [← hr2]
  have : r^2 ≤ 31/20 := by nlinarith
  nlinarith

end
end FangHuang
