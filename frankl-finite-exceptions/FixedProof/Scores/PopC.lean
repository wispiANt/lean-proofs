module

public import FixedProof.Scores.PopB
public import FixedProof.Scores.P43B

@[expose] public section

/-! # Proposition 47, step (ii): the test function `φ - 1`, exponential moments of the scores -/

open Finset LastTools
open scoped BigOperators Classical
namespace Last.Sc

/-- `φ - 1` is a smooth even function -/
theorem phi_ev {lam Λ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ Λ) : Ev (fun x => phi lam x - 1) (fun x => -(lam * x) * phi lam x) (fun x => (lam ^ 2 * x ^ 2 - lam) * phi lam x) (3 * Λ) (10 * (Λ + Λ ^ 2)) := by
  have d0 : ∀ x, HasDerivAt (phi lam) (-(lam * x) * phi lam x) x := fun x => by simpa using phi_scaled (lam := lam) one_pos x
  have d1 : ∀ x, HasDerivAt (fun x => -(lam * x) * phi lam x) ((lam ^ 2 * x ^ 2 - lam) * phi lam x) x := fun x => by simpa using phi_scaled2 (lam := lam) one_pos x
  have d2 : ∀ x, HasDerivAt (fun x => (lam ^ 2 * x ^ 2 - lam) * phi lam x) ((lam ^ 2 * (2 * x)) * phi lam x + (lam ^ 2 * x ^ 2 - lam) * (-(lam * x) * phi lam x)) x := fun x => by
    have := (((hasDerivAt_pow 2 x).const_mul (lam ^ 2)).sub_const lam).mul (d0 x)
    exact (show HasDerivAt (fun x => (lam ^ 2 * x ^ 2 - lam) * phi lam x) _ x from this).congr_deriv (by simp)
  have b3 : ∀ x, |(lam ^ 2 * (2 * x)) * phi lam x + (lam ^ 2 * x ^ 2 - lam) * (-(lam * x) * phi lam x)| ≤ 10 * (Λ + Λ ^ 2) := fun x => by
    have p0 := phi_pos lam x
    have p1 := phi_le_one h0 x
    obtain ⟨m1, m2⟩ := phi_mom h0 x
    have a0 := abs_nonneg x
    have hx : |x| ≤ (1 + x ^ 2) / 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    have h3 : x ^ 2 * |x| ≤ (x ^ 2 + x ^ 4) / 2 := by nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
    have e : (lam ^ 2 * (2 * x)) * phi lam x + (lam ^ 2 * x ^ 2 - lam) * (-(lam * x) * phi lam x) = x * (3 * lam ^ 2 - lam ^ 3 * x ^ 2) * phi lam x := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos p0]
    have w1 : 0 ≤ lam ^ 2 := by positivity
    have w2 : 0 ≤ lam ^ 3 * x ^ 2 := by positivity
    have k1 : |3 * lam ^ 2 - lam ^ 3 * x ^ 2| ≤ 3 * lam ^ 2 + lam ^ 3 * x ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : |x| * |3 * lam ^ 2 - lam ^ 3 * x ^ 2| ≤ 3 * lam ^ 2 * ((1 + x ^ 2) / 2) + lam ^ 3 * ((x ^ 2 + x ^ 4) / 2) := by
      calc _ ≤ |x| * (3 * lam ^ 2 + lam ^ 3 * x ^ 2) := by gcongr
        _ = 3 * lam ^ 2 * |x| + lam ^ 3 * (x ^ 2 * |x|) := by ring
        _ ≤ _ := by gcongr
    have k3 : 0 ≤ lam ^ 2 := by positivity
    calc _ ≤ (3 * lam ^ 2 * ((1 + x ^ 2) / 2) + lam ^ 3 * ((x ^ 2 + x ^ 4) / 2)) * phi lam x := by gcongr
      _ = 3 / 2 * (lam ^ 2 * phi lam x) + 3 / 2 * (lam * (lam * x ^ 2 * phi lam x)) + 1 / 2 * (lam ^ 2 * (lam * x ^ 2 * phi lam x)) + 1 / 2 * (lam * (lam ^ 2 * x ^ 4 * phi lam x)) := by ring
      _ ≤ 3 / 2 * (lam ^ 2 * 1) + 3 / 2 * (lam * 2) + 1 / 2 * (lam ^ 2 * 2) + 1 / 2 * (lam * 8) := by gcongr
      _ ≤ 10 * (lam + lam ^ 2) := by linarith
      _ ≤ _ := by gcongr
  refine ⟨fun x => (d0 x).sub_const 1, d1, fun x => ?_, fun x y => ?_, fun x => by unfold phi; simp⟩
  · have := phi_scaled2_le (P := 1) h0 x
    simp only [div_one, one_pow] at this
    linarith
  · have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (d2 z).hasDerivWithinAt) (fun z _ => b3 z) (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using this

variable {α : Type*} [DecidableEq α] {U V : Finset α} {κ e : ℤ}

theorem smean_exp_one {M : Finset α} {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) {D : ℝ} (hD : 0 < D) (hq : ∑ x ∈ M, c x ^ 2 ≤ D ^ 2) {l : ℝ} (hl : |l| = 1 / D) :
    smean M k (fun X => Real.exp (l * ∑ x ∈ X, c x)) ≤ Real.exp 3 := by
  have hL : ∀ x ∈ M, |c x| ≤ D := fun x hx => abs_le_of_sq_le_sq ((single_le_sum (fun y _ => sq_nonneg (c y)) hx).trans hq) hD.le
  refine (smean_exp_linear hk hc hL l).trans (Real.exp_le_exp.2 ?_)
  have l2 : l ^ 2 = 1 / D ^ 2 := by rw [← sq_abs, hl, div_pow, one_pow]
  have e1 : |l| * D = 1 := by rw [hl]; field_simp
  rw [e1, l2]
  have k1 : (k : ℝ) / M.card ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)
  have s0 : 0 ≤ ∑ x ∈ M, c x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : 1 / D ^ 2 * ((k : ℝ) / M.card * ∑ x ∈ M, c x ^ 2) ≤ 1 := by
    calc _ ≤ 1 / D ^ 2 * (1 * D ^ 2) := by gcongr
      _ = 1 := by field_simp
  calc _ ≤ 1 * Real.exp 1 := by gcongr
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-- exponential moments of the score of a row -/
theorem score_exp {n : ℕ} {U V : Finset (Fin n)} {d : Fin n → ℝ} {D : ℝ} (hD : 0 < D) (hd : Score U V d (D ^ 2)) (j : ℤ) : E2 U V (atR κ e j fun X Y => Real.exp (|zs d X Y| / D)) ≤ 1000 := by
  have hU : (pI U κ j).card ≤ U.card := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hV : (pO V e j).card ≤ V.card := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have one : ∀ l : ℝ, |l| = 1 / D → E2 U V (atR κ e j fun X Y => Real.exp (l * zs d X Y)) ≤ 404 := fun l hl => by
    have a1 := smean_exp_one hU hd.cU hD hd.qU hl
    have a2 := smean_exp_one hV hd.cV hD hd.qV hl
    rw [row_smean]
    have e1 : (smean U (pI U κ j).card fun X => smean V (pO V e j).card fun Y => Real.exp (l * zs d X Y)) =
        smean U (pI U κ j).card (fun X => Real.exp (l * ∑ x ∈ X, d x)) * smean V (pO V e j).card fun Y => Real.exp (l * ∑ y ∈ Y, d y) := by
      unfold smean zs
      rw [expect_mul]
      refine expect_congr rfl fun X _ => ?_
      rw [mul_expect]
      exact expect_congr rfl fun Y _ => by rw [← Real.exp_add]; ring_nf
    rw [e1]
    have n2 : 0 ≤ smean V (pO V e j).card fun Y => Real.exp (l * ∑ y ∈ Y, d y) := by unfold smean; exact expect_nonneg fun _ _ => (Real.exp_pos _).le
    calc _ ≤ Real.exp 3 * Real.exp 3 := mul_le_mul a1 a2 n2 (Real.exp_pos _).le
      _ = Real.exp 1 ^ 6 := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ 2.7182818286 ^ 6 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  have o1 := one (1 / D) (abs_of_pos (by positivity))
  have o2 := one (-(1 / D)) (by rw [abs_neg, abs_of_pos (by positivity)])
  have : E2 U V (atR κ e j fun X Y => Real.exp (|zs d X Y| / D)) ≤ E2 U V fun w w' => atR κ e j (fun X Y => Real.exp (1 / D * zs d X Y)) w w' + atR κ e j (fun X Y => Real.exp (-(1 / D) * zs d X Y)) w w' := by
    refine E2_mono fun w w' => ?_
    simp only [atR]
    set z := zs d (w.im (pI U κ j)) (w'.im (pO V e j))
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · rw [show z / D = 1 / D * z by ring]; linarith [Real.exp_pos (-(1 / D) * z)]
    · rw [show -z / D = -(1 / D) * z by ring]; linarith [Real.exp_pos (1 / D * z)]
  rw [E2_add] at this
  linarith

end Last.Sc
