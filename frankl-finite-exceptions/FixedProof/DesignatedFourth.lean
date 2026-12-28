module

public import FixedProof.DesignationMarginals
public import FixedProof.FreeScore

@[expose] public section

open Finset LastTools
open scoped Pointwise

namespace Last.Signs

noncomputable def fourthEnvelope (A V : ℝ) : ℝ :=
  ((8 : ℕ) : ℝ) * (momC ((4 : ℕ) : ℝ) * (V ^ 2 + ((4 : ℕ) : ℝ) * A ^ 2 * V) + A ^ 4)

theorem uniform_fourth {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ}
    (fit : k ≤ I.card) (c : α → ℝ) (centre : ∑ x ∈ I, c x = 0)
    {A V : ℝ} (A₀ : 0 ≤ A) (bound : ∀ x ∈ I, |c x| ≤ A)
    (hV : (k : ℝ) / I.card * (∑ x ∈ I, c x ^ 2) ≤ V) :
    smean I k (fun S => (∑ x ∈ S, c x) ^ 4) ≤ fourthEnvelope A V := by
  let W := (k : ℝ) / I.card * (∑ x ∈ I, c x ^ 2)
  have W₀ : 0 ≤ W := by unfold W; positivity
  have base := smean_abs_rpow fit centre A₀ bound (s := (4 : ℝ)) (by norm_num)
  have even (z : ℝ) : |z| ^ (4 : ℝ) = z ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  have sqrt_four : √W ^ (4 : ℝ) = W ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt W₀]
  change smean I k (fun S => |∑ x ∈ S, c x| ^ (4 : ℝ)) ≤
    momC 4 * (√W ^ (4 : ℝ) + W * A ^ ((4 : ℝ) - 2)) at base
  simp only [even, sqrt_four, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two] at base
  have inner : W ^ 2 + W * A ^ 2 ≤ V ^ 2 + 4 * A ^ 2 * V := by
    have wp := pow_le_pow_left₀ W₀ hV 2
    have wm := mul_le_mul_of_nonneg_right hV (sq_nonneg A)
    have vp : 0 ≤ V * A ^ 2 := mul_nonneg (W₀.trans hV) (sq_nonneg A)
    nlinarith only [wp, wm, vp]
  refine base.trans ((mul_le_mul_of_nonneg_left inner (momC_pos 4).le).trans ?_)
  norm_num only [fourthEnvelope, Nat.cast_ofNat]
  have nonneg : 0 ≤ momC 4 * (V ^ 2 + 4 * A ^ 2 * V) := by
    have v0 : 0 ≤ V := W₀.trans hV
    exact mul_nonneg (momC_pos 4).le (by positivity)
  linarith only [nonneg, show 0 ≤ A ^ 4 by positivity]

variable {n m d K L r t u : ℕ}

/-- Fourth moments of the actual designated side sums, under the full
prescribed law rather than a change of density on the observed row. -/
theorem designated_fourths (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (nonempty : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) {A V : ℝ} (A₀ : 0 ≤ A)
    (bound : ∀ x, |c x| ≤ A)
    (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ V)
    (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ V) :
    dmean n m t u (pin p m G) (fun σ => lin c (σ • holes n m t) ^ 4) ≤ fourthEnvelope A V ∧
    dmean n m t u (pin p m G) (fun σ => lin c (σ • reps n (u + t - 1)) ^ 4) ≤ fourthEnvelope A V := by
  let I := inside n m
  let O := (inside n m)ᶜ
  let H := holes n m t
  let R := reps n (u + t - 1)
  have hm := s.hm
  have sizes := s.mn
  have subH : H ⊆ I := by
    intro x hx
    simp only [H, holes, mem_filter, mem_univ, true_and] at hx
    exact mem_inside.mpr hx.2
  have subR : R ⊆ O := by
    intro x hx
    simp only [R, reps, mem_filter, mem_univ, true_and] at hx
    exact mem_compl.mpr (fun hi => by rw [mem_inside] at hi; omega)
  have ci : I.card = m := card_inside s.mln
  have co : O.card = n - m := card_outside s.mln
  have cH : H.card = t - 1 := card_holes (by omega) s.mln s.ht
  have cR : R.card = u + t - 1 := card_reps (by omega)
  have H₀ : 0 < H.card := by omega
  have R₀ : 0 < R.card := by omega
  have I₁ : 1 < I.card := by omega
  have O₁ : 1 < O.card := by omega
  have fH := card_le_card subH
  have fR := card_le_card subR
  have sci : ∑ x ∈ I, c x = 0 := centre.1
  have sco : ∑ x ∈ O, c x = 0 := centre.2
  have vi : (H.card : ℝ) / I.card * (∑ x ∈ I, c x ^ 2) ≤ V := by
    rw [cH, ci]
    exact (mul_le_mul_of_nonneg_left
      (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)).trans Vi
  have vo : (R.card : ℝ) / O.card * (∑ x ∈ O, c x ^ 2) ≤ V := by
    rw [cR, co]
    exact (mul_le_mul_of_nonneg_left
      (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)).trans Vo
  have in_marg := designation_marginals (G := G) p subH subR (fun X => lin c X ^ 4) (fun _ => 1)
  have out_marg := designation_marginals (G := G) p subH subR (fun _ => 1) (fun Y => lin c Y ^ 4)
  unfold dmean
  cases p
  · have mass : smean (inside n m) H.card (labelDensity (inside n m) G H.card) = 1 :=
      (slice_density I₁ hG nonempty H₀ fH).1
    have const : smean (inside n m)ᶜ R.card (fun _ => (1 : ℝ)) = 1 := smean_const fR 1
    simp only [↓reduceIte, reduceCtorEq, one_mul, mul_one, const, mass] at in_marg out_marg
    exact ⟨in_marg.trans_le (pinned_fourth I₁ hG nonempty H₀ fH c sci A₀ (fun x _ => bound x) vi),
      out_marg.trans_le (uniform_fourth fR c sco A₀ (fun x _ => bound x) vo)⟩
  · have mass : smean (inside n m)ᶜ R.card (labelDensity (inside n m)ᶜ G R.card) = 1 :=
      (slice_density O₁ hG nonempty R₀ fR).1
    have const : smean (inside n m) H.card (fun _ => (1 : ℝ)) = 1 := smean_const fH 1
    simp only [↓reduceIte, reduceCtorEq, one_mul, mul_one, const, mass] at in_marg out_marg
    exact ⟨in_marg.trans_le (uniform_fourth fH c sci A₀ (fun x _ => bound x) vi),
      out_marg.trans_le (pinned_fourth O₁ hG nonempty R₀ fR c sco A₀ (fun x _ => bound x) vo)⟩

end Last.Signs
