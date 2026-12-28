module

public import FixedProof.Scores.SplitA

@[expose] public section

/-! Lemma 42, one conditional law: the score of a uniform set in `M ∪ M'`, for scores that are not centred there. -/
open Finset MeasureTheory LastTools

namespace Last.Sc
variable {α : Type*} [DecidableEq α] {g g1 g2 : ℝ → ℝ} {B₁ B₂ B₃ : ℝ}

/-- the mean of the scores on `M` -/
noncomputable def mu (M : Finset α) (c : α → ℝ) : ℝ := (∑ x ∈ M, c x) / M.card
/-- the sum of the squares of the recentred scores -/
noncomputable def ss (M : Finset α) (c : α → ℝ) : ℝ := ∑ x ∈ M, (c x - mu M c) ^ 2

theorem mu_sum (M : Finset α) (c : α → ℝ) : ∑ x ∈ M, (c x - mu M c) = 0 := by
  rcases M.eq_empty_or_nonempty with rfl | h
  · simp
  have : (M.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mu]; field_simp; ring

theorem ss_eq (M : Finset α) (c : α → ℝ) : ss M c = ∑ x ∈ M, c x ^ 2 - M.card * mu M c ^ 2 := by
  have h : ss M c = ∑ x ∈ M, c x ^ 2 - 2 * mu M c * ∑ x ∈ M, (c x - mu M c) - M.card * mu M c ^ 2 := by
    unfold ss
    rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h, mu_sum]; ring

theorem ss_nonneg (M : Finset α) (c : α → ℝ) : 0 ≤ ss M c := sum_nonneg fun _ _ => sq_nonneg _

theorem mu_abs {M : Finset α} {c : α → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ M, |c x| ≤ a) : |mu M c| ≤ a := by
  unfold mu
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simpa using ha
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast hM.card_pos)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-- one side, any scores -/
theorem slice_any {M : Finset α} {k : ℕ} (hk : k ≤ M.card) (t : Tame g g1 g2 B₁ B₂ B₃) {c : α → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ M, |c x| ≤ a) (e : ℝ) :
    |smean M k (fun X => g (e + ∑ x ∈ X, c x)) - ∫ z, g (e + k * mu M c + √(vfac M k * ss M c) * z) ∂gau| ≤
      a * (32 * B₂ * √(∑ x ∈ M, c x ^ 2) + 8 * B₃ * ∑ x ∈ M, c x ^ 2) := by
  have p2 := t.p2
  have p3 := t.p3
  have h' : ∀ x ∈ M, |c x - mu M c| ≤ 2 * a := fun x hx => by linarith [abs_sub (c x) (mu M c), h x hx, mu_abs ha h]
  have key := slice_smooth (g := fun x => g (e + k * mu M c + x)) (g1 := fun x => g1 (e + k * mu M c + x)) (g2 := fun x => g2 (e + k * mu M c + x)) hk
    (mu_sum M c) (fun x => (t.d1 _).comp_const_add _ x) (fun x => (t.d2 _).comp_const_add _ x) (A₀ := 0) (A₁ := B₂) le_rfl p2 p3
    (fun x y => by have := t.lip (e + k * mu M c + x) (e + k * mu M c + y); rwa [add_sub_add_left_eq_sub] at this)
    (fun x => by rw [zero_mul, add_zero]; exact t.b2 _)
  obtain ⟨e1, e2⟩ := slice_err (by positivity) h'
  have e3 : ∑ x ∈ M, (c x - mu M c) ^ 2 ≤ ∑ x ∈ M, c x ^ 2 := by
    have := ss_eq M c; unfold ss at this; rw [this]
    have : 0 ≤ (M.card : ℝ) * mu M c ^ 2 := by positivity
    linarith
  have e4 : smean M k (fun X => g (e + ∑ x ∈ X, c x)) = smean M k (fun X => g (e + k * mu M c + ∑ x ∈ X, (c x - mu M c))) :=
    smean_congr fun X _ hX => by rw [sum_sub_distrib, sum_const, hX, nsmul_eq_mul]; congr 1; ring
  rw [e4]
  refine key.trans ?_
  rw [zero_mul, add_zero]
  calc _ ≤ 8 * B₂ * (2 * (2 * a) * √(∑ x ∈ M, (c x - mu M c) ^ 2)) + 4 * B₃ * (2 * a * ∑ x ∈ M, (c x - mu M c) ^ 2) := by gcongr
    _ ≤ 8 * B₂ * (2 * (2 * a) * √(∑ x ∈ M, c x ^ 2)) + 4 * B₃ * (2 * a * ∑ x ∈ M, c x ^ 2) := by gcongr
    _ = _ := by ring

theorem vfac_01 {M : Finset α} {k : ℕ} (hk : k ≤ M.card) : 0 ≤ vfac M k ∧ vfac M k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | h1
  · simp [vfac]
  rcases hk.eq_or_lt with rfl | h2
  · simp [vfac]
  exact ⟨(vfac_pos h1 h2).le, (vfac_le h1 h2).trans (by norm_num)⟩

/-- both sides: normal approximation with the conditional mean and the conditional variance -/
theorem two_any {M M' : Finset α} {k k' : ℕ} (hk : k ≤ M.card) (hk' : k' ≤ M'.card) (t : Tame g g1 g2 B₁ B₂ B₃) {c : α → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ M, |c x| ≤ a) (h' : ∀ x ∈ M', |c x| ≤ a) :
    |(smean M k fun X => smean M' k' fun Y => g (∑ x ∈ X, c x + ∑ y ∈ Y, c y)) -
        ∫ z, g (k * mu M c + k' * mu M' c + √(vfac M k * ss M c + vfac M' k' * ss M' c) * z) ∂gau| ≤
      a * (32 * B₂ * √(∑ x ∈ M, c x ^ 2) + 8 * B₃ * ∑ x ∈ M, c x ^ 2) + a * (32 * B₂ * √(∑ x ∈ M', c x ^ 2) + 8 * B₃ * ∑ x ∈ M', c x ^ 2) := by
  set E := a * (32 * B₂ * √(∑ x ∈ M, c x ^ 2) + 8 * B₃ * ∑ x ∈ M, c x ^ 2)
  set E' := a * (32 * B₂ * √(∑ x ∈ M', c x ^ 2) + 8 * B₃ * ∑ x ∈ M', c x ^ 2)
  have p := mul_nonneg (vfac_01 hk).1 (ss_nonneg M c)
  have p' := mul_nonneg (vfac_01 hk').1 (ss_nonneg M' c)
  set s := √(vfac M k * ss M c)
  set s' := √(vfac M' k' * ss M' c)
  set u := (k : ℝ) * mu M c
  set u' := (k' : ℝ) * mu M' c
  have st1 : |(smean M k fun X => smean M' k' fun Y => g (∑ x ∈ X, c x + ∑ y ∈ Y, c y)) - smean M k fun X => ∫ z, g (∑ x ∈ X, c x + u' + s' * z) ∂gau| ≤ E' := by
    rw [← smean_sub]
    have b := fun X : Finset α => slice_any hk' t ha h' (∑ x ∈ X, c x)
    rw [abs_le]; constructor
    · rw [← smean_const (M := M) hk (-E')]; exact smean_mono fun X _ _ => (abs_le.mp (b X)).1
    · exact (smean_mono fun X _ _ => (abs_le.mp (b X)).2).trans_eq (smean_const hk _)
  have ig : ∀ X : Finset α, Integrable (fun z => g (u' + s' * z + ∑ x ∈ X, c x)) gau := fun X => by
    refine (t.int (∑ x ∈ X, c x + u') s').congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only; congr 1; ring
  have sw : (smean M k fun X => ∫ z, g (∑ x ∈ X, c x + u' + s' * z) ∂gau) = ∫ z, smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)) ∂gau := by
    rw [integral_smean M k ig]
    congr 1; ext X; congr 1; ext z; congr 1; ring
  have cv : ∫ w, (∫ z, g (u' + s' * w + u + s * z) ∂gau) ∂gau = ∫ z, g (u + u' + √(vfac M k * ss M c + vfac M' k' * ss M' c) * z) ∂gau := by
    have := t.conv (u + u') s s'
    rw [Real.sq_sqrt p, Real.sq_sqrt p'] at this
    rw [← this]; congr 1; ext w; congr 1; ext z; congr 1; ring
  have i1 := integrable_smean M k ig
  have b := fun z : ℝ => slice_any hk t ha h (u' + s' * z)
  have st2 : |∫ z, smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)) ∂gau - ∫ w, (∫ z, g (u' + s' * w + u + s * z) ∂gau) ∂gau| ≤ E := by
    have i4 : Integrable (fun w => ∫ z, g (u' + s' * w + u + s * z) ∂gau) gau := by
      have mc : AEStronglyMeasurable (fun w => ∫ z, g (u' + s' * w + u + s * z) ∂gau) gau := by
        refine (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => g (u' + s' * p.1 + u + s * p.2)) ?_).aestronglyMeasurable
        exact Continuous.stronglyMeasurable (by have := t.cont; fun_prop)
      refine (i1.norm.add (integrable_const E)).mono' mc (Filter.Eventually.of_forall fun z => ?_)
      have b1 := b z
      rw [abs_sub_comm] at b1
      have b2 := abs_add_le (smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)))
        (∫ w, g (u' + s' * z + u + s * w) ∂gau - smean M k (fun X => g (u' + s' * z + ∑ x ∈ X, c x)))
      rw [add_sub_cancel] at b2
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      linarith
    rw [← integral_sub i1 i4, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := E) (Filter.Eventually.of_forall fun z => ?_)).trans (by simp)
    exact b z
  rw [sw] at st1
  rw [cv] at st2
  have t3 := (abs_add_le _ _).trans (add_le_add st1 st2)
  rw [sub_add_sub_cancel] at t3
  linarith

end Last.Sc
