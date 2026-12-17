module

public import Kurz.Basic

public noncomputable section
namespace Kurz
open Finset
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
  {S : Finset V} {d r : ℕ}

theorem scale_pos' (r : ℕ) : 0 < scale r := by unfold scale; positivity

omit [Fintype V] in
theorem binary_cancel (x : V) : x + x = 0 := by
  rw [← two_smul F, show (2 : F) = 0 from by decide, zero_smul]

omit [Fintype V] in
theorem sign_product (ξ : Dual V) (x y : V) : chi ξ (x+y) = chi ξ x * chi ξ y := by
  unfold chi
  rw [map_add]
  have casesF : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases casesF (ξ x) with h|h <;> rcases casesF (ξ y) with k|k <;>
    simp [h, k, CharTwo.add_self_eq_zero]

omit [Fintype V] in
theorem sign_abs (ξ : Dual V) (x : V) : |chi ξ x| = 1 := by
  unfold chi
  split <;> simp

omit [AddCommGroup V] [Module F V] in
theorem point_sum (S : Finset V) (f : V → ℝ) :
    ∑ x, ind S x * f x = ∑ x ∈ S, f x := by
  simp [ind, ite_mul]

omit [Module F V] in
theorem weighted_sum (S : Finset V) (d : ℕ) (f : V → ℝ) :
    ∑ x, weight S d x * f x = (∑ x ∈ S, f x) + d * f 0 := by
  simp only [weight, add_mul, sum_add_distrib, point_sum]
  simp

omit [Fintype V] in
theorem card_real (h : Input S r d) :
    (S.card : ℝ) + d = (d : ℝ) * scale r := by
  rw [h.size, Nat.cast_mul, Nat.cast_sub (scale_pos' r), Nat.cast_one]
  ring

theorem lattice_of_input (h : Input S r d) (ξ : Dual V) :
    ∃ z : ℤ, walsh (weight S d) ξ = (scale r : ℝ) * z := by
  obtain ⟨n, hn⟩ := h.div ξ
  refine ⟨(d : ℤ) - n, ?_⟩
  have hs : (∑ x ∈ S, chi ξ x) = (S.card : ℝ) -
      2 * (S.filter fun x => ξ x ≠ 0).card := by
    calc
      _ = ∑ x ∈ S, ((1 : ℝ) - 2 * (if ξ x ≠ 0 then 1 else 0)) := by
        apply sum_congr rfl
        intro x _
        by_cases hx : ξ x = 0 <;> norm_num [chi,hx]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_filter]; simp
  unfold walsh
  rw [weighted_sum, hs, hn, show chi ξ 0 = 1 by simp [chi]]
  have hc := card_real h
  unfold scale at *
  push_cast at *
  rw [pow_succ] at *
  linarith

theorem lattice_gap {M a : ℝ} (hm : 0 ≤ M) (ha : ∃ z : ℤ, a = M * z) :
    a = 0 ∨ M ≤ |a| := by
  obtain ⟨z, rfl⟩ := ha
  by_cases hz : z = 0
  · simp [hz]
  right
  rw [abs_mul, abs_of_nonneg hm]
  exact le_mul_of_one_le_right hm (by exact_mod_cast Int.one_le_abs hz)

variable [Fintype (Dual V)]

theorem invert_sum (ho : Orth (V := V)) (f : V → ℝ) (x : V) :
    (∑ ξ, walsh f ξ * chi ξ x) = (Fintype.card (Dual V) : ℝ) * f x := by
  simp only [walsh, sum_mul, mul_assoc, ← sign_product]
  rw [sum_comm]
  unfold Orth at ho
  simp_rw [← mul_sum, ho]
  have hz (a : V) : a + x = 0 ↔ a = x := by
    rw [← show x + x = 0 from binary_cancel x, add_left_inj]
  simp [hz, mul_ite, mul_comm]

theorem bilinear_sum (ho : Orth (V := V)) (f g : V → ℝ) :
    (∑ ξ, walsh f ξ * walsh g ξ) =
      (Fintype.card (Dual V) : ℝ) * ∑ x, f x * g x := by
  calc
    _ = ∑ ξ, ∑ x, walsh f ξ * chi ξ x * g x := by
      apply sum_congr rfl
      intro ξ _
      conv => lhs; rhs; unfold walsh
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, invert_sum ho, mul_assoc]
      rw [mul_sum]

theorem spectral (ho : Orth (V := V)) (h : Input S r d) (hd : d ≤ scale r) :
    Spectrum S r d := by
  let N : ℝ := Fintype.card (Dual V)
  let M : ℝ := scale r
  let f := walsh (weight S d)
  have hm : 0 < M := by unfold M; exact_mod_cast scale_pos' r
  have hn : 0 ≤ N := by unfold N; positivity
  have hdm : (d : ℝ) ≤ M := by unfold M; exact_mod_cast hd
  have hs : ∑ ξ, f ξ = N * d := by
    simpa [f,N,weight,ind,chi,h.zero] using invert_sum ho (weight S d) 0
  have h2 : ∑ ξ, f ξ ^ 2 = N * (d * M - d + (d : ℝ)^2) := by
    simp only [sq, f, bilinear_sum ho, weighted_sum]
    have ha : ∑ x ∈ S, weight S d x = (S.card : ℝ) := by
      rw [sum_congr (g := fun _ => (1 : ℝ)) rfl (fun x hx => by
        have hx0 : x ≠ 0 := by rintro rfl; exact h.zero hx
        simp [weight, ind, hx, hx0])]
      simp
    rw [ha, show weight S d 0 = d by simp [weight, ind, h.zero]]
    congr 2
    unfold M
    linarith [card_real h]
  have hl : M * (∑ ξ, |f ξ|) ≤ ∑ ξ, f ξ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro ξ _
    rcases lattice_gap hm.le (lattice_of_input h ξ) with h0|ha
    · change f ξ = 0 at h0
      simp [h0]
    · exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (by rw [← sq, sq_abs])
  have hu : (∑ ξ, f ξ ^ 2) ≤ 2 * (d : ℝ) * M * N := by
    rw [h2, mul_comm _ N]
    apply mul_le_mul_of_nonneg_left _ hn
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨lattice_of_input h, ?_, ?_, hu⟩
  · apply le_of_mul_le_mul_left _ hm
    exact (hl.trans hu).trans_eq (by unfold M N; ring)
  · have he : (∑ ξ, max 0 (-f ξ)) = ((∑ ξ, |f ξ|) - ∑ ξ, f ξ) / 2 := by
      rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro ξ _
      rcases le_total 0 (f ξ) with hp|hp
      · rw [abs_of_nonneg hp, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonpos hp, max_eq_right (by linarith)]; ring
    change (∑ ξ, max 0 (-f ξ)) ≤ (d : ℝ)^2 / M * N
    rw [he, hs]
    rw [h2] at hl
    field_simp
    nlinarith [mul_nonneg hn (Nat.cast_nonneg (α := ℝ) d), mul_nonneg hn (sq_nonneg (d : ℝ))]
end Kurz
