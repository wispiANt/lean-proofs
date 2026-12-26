module

public import FourPSD.Statement

@[expose] public section

/-! Consequences of the quantitative gap. All arguments apply over either field. -/
noncomputable section
namespace Four
open ContinuousLinearMap
open scoped InnerProduct ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

private lemma four_amgm (a b c d : ℝ) :
    4 * (a*b*c*d) ≤ a^4 + b^4 + c^4 + d^4 := by
  linarith only [sq_nonneg (a^2-b^2), sq_nonneg (c^2-d^2), sq_nonneg (a*b-c*d)]

private lemma four_amgm_eq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a^4 + b^4 + c^4 + d^4 ≤ 4 * (a*b*c*d)) :
    b = a ∧ c = a ∧ d = a := by
  have aux : ∀ p q r s : ℝ, 0 ≤ p → 0 ≤ q →
      p^4 + q^4 + r^4 + s^4 ≤ 4 * (p*q*r*s) → p = q := by
    intro p q r s hp hq he
    have z : (p^2 - q^2)^2 ≤ 0 := by
      linarith only [he, sq_nonneg (r^2-s^2), sq_nonneg (p*q-r*s)]
    have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))
    nlinarith
  exact ⟨aux b a c d hb ha (by linarith), aux c a b d hc ha (by linarith),
    aux d a b c hd ha (by linarith)⟩

private lemma scalar_stability {a b c d ε : ℝ} (ha : 0 ≤ a)
    (hs : a^4 + b^4 + c^4 + d^4 = 4) (hp : 1 - ε ≤ a*b*c*d) :
    |a - 1| ≤ Real.sqrt ε := by
  have h₁ : b*c*d ≤ 2 - a := by
    linarith only [hs, four_amgm 1 b c d, four_amgm a 1 1 1]
  exact Real.abs_le_sqrt (by linarith only [hp, mul_le_mul_of_nonneg_left h₁ ha])

variable (A : Label → E →L[𝕜] E)

private def P : ℝ := ∏ i, ‖A i‖

private lemma perm_P (σ : Equiv.Perm Label) :
    ‖A (σ 0)‖ * ‖A (σ 1)‖ * ‖A (σ 2)‖ * ‖A (σ 3)‖ = P A := by
  simpa only [Fin.prod_univ_four, P] using Equiv.prod_comp σ (fun i => ‖A i‖)

private lemma best_order :
    ∃ σ : Equiv.Perm Label, D A ≤ ‖A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)‖ := by
  let f (σ : Equiv.Perm Label) := ‖A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)‖
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨σ, ?_⟩
  have h : ∑ τ, f τ ≤ ∑ _ : Equiv.Perm Label, f σ := Finset.sum_le_sum hσ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    show Nat.factorial 4 = 24 by decide, nsmul_eq_mul] at h
  change (∑ τ, f τ) / 24 ≤ f σ
  push_cast at h
  linarith

private lemma prod_bound (T U V X : E →L[𝕜] E) :
    ‖T * U * V * X‖ ≤ ‖T‖ * ‖U‖ * ‖V‖ * ‖X‖ := by
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

private lemma D_le_P : D A ≤ P A := by
  obtain ⟨σ,h⟩ := best_order A
  rw [← perm_P A σ]
  exact h.trans (prod_bound _ _ _ _)

private lemma P_le_H : P A ≤ H A := by
  rw [P, H, Fin.prod_univ_four, Fin.sum_univ_four]
  linarith only [four_amgm ‖A 0‖ ‖A 1‖ ‖A 2‖ ‖A 3‖]

lemma D_le_H : D A ≤ H A := (D_le_P A).trans (P_le_H A)

private lemma eq_norms (h : H A ≤ D A) (i : Label) : ‖A i‖ = ‖A 0‖ := by
  have hh := h.trans (D_le_P A)
  rw [P, H, Fin.prod_univ_four, Fin.sum_univ_four] at hh
  obtain ⟨h₁,h₂,h₃⟩ := four_amgm_eq (norm_nonneg (A 0)) (norm_nonneg (A 1))
    (norm_nonneg (A 2)) (norm_nonneg (A 3)) (by linarith)
  fin_cases i
  · rfl
  · exact h₁
  · exact h₂
  · exact h₃

private lemma norm_stability {ε : ℝ} (h : H A = 1) (he : 1 - ε ≤ D A) (i : Label) :
    |‖A i‖ - 1| ≤ Real.sqrt ε := by
  let σ := Equiv.swap i (0 : Label)
  have eq := Equiv.sum_comp σ (fun j => ‖A j‖ ^ 4)
  rw [Fin.sum_univ_four] at eq
  unfold H at h
  rw [← show σ 0 = i by simp [σ]]
  exact scalar_stability (norm_nonneg _) (b := ‖A (σ 1)‖) (c := ‖A (σ 2)‖) (d := ‖A (σ 3)‖)
    (by linarith) (by rw [perm_P]; exact he.trans (D_le_P A))

-- Test positivity on x - T x. This proves the step estimate directly.
private lemma step_sq {T : E →L[𝕜] E} (hT : T.IsPositive) (hc : ‖T‖ ≤ 1) (x : E) :
    ‖T x - x‖^2 ≤ ‖x‖^2 - ‖T x‖^2 := by
  have hp := hT.re_inner_nonneg_left (x - T x)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    hT.inner_left_eq_inner_right (T x) x, map_sub, map_sub, map_sub,
    inner_self_eq_norm_sq] at hp
  have h₁ := (T.le_opNorm (T x)).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have h₂ := (re_inner_le_norm (𝕜 := 𝕜) (T (T x)) (T x)).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  rw [norm_sub_sq (𝕜 := 𝕜)]
  linarith only [hp, h₂]

private lemma step_from {T : E →L[𝕜] E} (hT : T.IsPositive) (hc : ‖T‖ ≤ 1) (y x : E) :
    ‖T y - y‖ ≤ dist y x + dist x (T x) := by
  have he : ‖T (y-x) - (y-x)‖ ≤ ‖y-x‖ := by
    nlinarith only [step_sq hT hc (y-x), norm_nonneg (y-x), sq_nonneg ‖T (y-x)‖]
  rw [dist_eq_norm, dist_comm x, dist_eq_norm]
  calc
    _ = ‖(T (y-x) - (y-x)) + (T x - x)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left he _)

private lemma path_sum {a b c d ε : ℝ} (he : 0 ≤ ε)
    (h : a^2 + b^2 + c^2 + d^2 ≤ 2 * ε) :
    a + b + c + d ≤ 3 * Real.sqrt ε := by
  have hs : (a+b+c+d)^2 ≤ (3 * Real.sqrt ε)^2 := by
    linarith only [h, Real.sq_sqrt he, he, sq_nonneg (a-b), sq_nonneg (c-d),
      sq_nonneg (a+b-c-d)]
  nlinarith only [hs, Real.sqrt_nonneg ε]

private lemma path_bound (B : Label → E →L[𝕜] E)
    (hB : ∀ i, (B i).IsPositive) (hc : ∀ i, ‖B i‖ ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hl : ε < 1)
    {y : E} (hy : ‖y‖ = 1)
    (ht : 1 - ε ≤ ‖B 0 (B 1 (B 2 (B 3 y)))‖) (i : Label) :
    ‖B i y - y‖ ≤ 3 * Real.sqrt ε := by
  let u := B 3 y
  let v := B 2 u
  let w := B 1 v
  let z := B 0 w
  have hz : (1 - ε)^2 ≤ ‖z‖^2 := pow_le_pow_left₀ (by linarith) ht 2
  have hs : dist y u + dist u v + dist v w + dist w z ≤ 3 * Real.sqrt ε := by
    apply path_sum he
    rw [dist_comm y, dist_comm u v, dist_comm v w, dist_comm w z]
    simp only [dist_eq_norm]
    have h₁ : ‖u-y‖^2 ≤ ‖y‖^2 - ‖u‖^2 := step_sq (hB 3) (hc 3) _
    have h₂ : ‖v-u‖^2 ≤ ‖u‖^2 - ‖v‖^2 := step_sq (hB 2) (hc 2) _
    have h₃ : ‖w-v‖^2 ≤ ‖v‖^2 - ‖w‖^2 := step_sq (hB 1) (hc 1) _
    have h₄ : ‖z-w‖^2 ≤ ‖w‖^2 - ‖z‖^2 := step_sq (hB 0) (hc 0) _
    rw [hy] at h₁
    linarith only [h₁,h₂,h₃,h₄,hz,sq_nonneg ε]
  have hv := dist_triangle y u v
  have hw := dist_triangle y v w
  have hwz : 0 ≤ dist w z := dist_nonneg
  have hvw : 0 ≤ dist v w := dist_nonneg
  have huv : 0 ≤ dist u v := dist_nonneg
  fin_cases i
  · exact (step_from (hB 0) (hc 0) y w).trans (show dist y w + dist w z ≤ _ by linarith)
  · exact (step_from (hB 1) (hc 1) y v).trans (show dist y v + dist v w ≤ _ by linarith)
  · exact (step_from (hB 2) (hc 2) y u).trans (show dist y u + dist u v ≤ _ by linarith)
  · change ‖u - y‖ ≤ _
    rw [← dist_eq_norm, dist_comm]
    linarith

private def B (i : Label) : E →L[𝕜] E := ((‖A i‖⁻¹ : ℝ) : 𝕜) • A i

private lemma norm_B (hp : 0 < P A) (i : Label) : ‖B A i‖ = 1 := by
  have hn : ‖A i‖ ≠ 0 := Finset.prod_ne_zero_iff.mp hp.ne' i (Finset.mem_univ _)
  simp [B, norm_smul, hn]

private lemma recover (hp : 0 < P A) (i : Label) (y : E) :
    A i y = (‖A i‖ : 𝕜) • B A i y := by
  have hn : ‖A i‖ ≠ 0 := Finset.prod_ne_zero_iff.mp hp.ne' i (Finset.mem_univ _)
  rw [B, smul_apply, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hn,
    RCLike.ofReal_one, one_smul]

private lemma factor (hp : 0 < P A) (σ : Equiv.Perm Label) (y : E) :
    ‖(A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)) y‖ =
      P A * ‖B A (σ 0) (B A (σ 1) (B A (σ 2) (B A (σ 3) y)))‖ := by
  simp only [mul_apply_eq_comp, recover A hp, map_smul, norm_smul, RCLike.norm_ofReal,
    abs_norm, ← mul_assoc]
  rw [← perm_P A σ]
  ring

variable [fd : FiniteDimensional 𝕜 E]
include fd

private lemma attain [Nontrivial E] (T : E →L[𝕜] E) : ∃ y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have := FiniteDimensional.proper_rclike 𝕜 E
  obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hy
  exact ⟨y,hy, le_antisymm (by simpa [hy] using T.le_opNorm y)
    (opNorm_le_of_unit_norm (norm_nonneg _) fun z hz => hm (by simpa using hz))⟩

private lemma common_approx (h : ∀ i, (A i).IsPositive) (hp : 0 < P A)
    {ε : ℝ} (he : 0 ≤ ε) (hl : ε < 1) (hd : P A * (1 - ε) ≤ D A) :
    ∃ y : E, ‖y‖ = 1 ∧ ∀ i, ‖B A i y - y‖ ≤ 3 * Real.sqrt ε := by
  have : Nontrivial E := by
    by_contra! hs
    have hz : ∀ i, A i = 0 := fun i => by ext; exact Subsingleton.elim _ _
    simp [P, hz] at hp
  obtain ⟨σ,hσ⟩ := best_order A
  obtain ⟨y,hy,ht⟩ := attain (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3))
  rw [← ht, factor A hp] at hσ
  have hn := le_of_mul_le_mul_left (hd.trans hσ) hp
  have hB : ∀ i, (B A i).IsPositive :=
    fun i => (h i).smul_of_nonneg (RCLike.ofReal_nonneg.mpr (by positivity))
  refine ⟨y,hy,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact path_bound (fun k => B A (σ k)) (fun k => hB _) (fun k => (norm_B A hp _).le)
    he hl hy hn j

omit fd in
private lemma common_exact {a : ℝ} {x : E} (ha : 0 ≤ a) (hx : ‖x‖ = 1)
    (h : ∀ i, ‖A i‖ = a ∧ A i x = (a : 𝕜) • x) : D A = W A := by
  have hword (i j k l : Label) : ‖A i * A j * A k * A l‖ = a^4 := by
    apply le_antisymm
    · simpa only [(h i).1,(h j).1,(h k).1,(h l).1,pow_succ,pow_zero,one_mul]
        using prod_bound (A i) (A j) (A k) (A l)
    have hb := (A i * A j * A k * A l).le_opNorm x
    simp only [mul_apply_eq_comp, (h l).2, map_smul, (h k).2, (h j).2, (h i).2, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg ha, hx, mul_one] at hb
    linarith
  simp only [D, W, hword, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

theorem comparison_of_gap (h : ∀ i, (A i).IsPositive)
    (gap : 1024 * (W A - D A) ≥ H A - D A) : Comparison A := by
  have hd := D_le_H A
  refine ⟨gap, sub_nonneg.mpr hd, by linarith, ?_⟩
  constructor
  · intro he
    rcases subsingleton_or_nontrivial E with hs | hn
    · exact Or.inl hs
    right
    have hh : H A ≤ D A := by linarith
    have ha := eq_norms A hh
    by_cases hz : ‖A 0‖ = 0
    · obtain ⟨y,hy,-⟩ := attain (A 0)
      refine ⟨0,y,le_rfl,hy,fun i => ⟨(ha i).trans hz, ?_⟩⟩
      simp [norm_eq_zero.mp ((ha i).trans hz)]
    have hp : 0 < P A := Finset.prod_pos fun i _ =>
      lt_of_le_of_ne (norm_nonneg _) (by rw [ha i]; exact Ne.symm hz)
    obtain ⟨y,hy,ht⟩ := common_approx A h hp (ε := 0) le_rfl zero_lt_one
      (by simpa using (P_le_H A).trans hh)
    refine ⟨‖A 0‖,y,norm_nonneg _,hy,fun i => ⟨ha i,?_⟩⟩
    have hb : B A i y = y := sub_eq_zero.mp (by simpa using ht i)
    rw [recover A hp, hb, ha]
  · rintro (hs | ⟨a,x,ha,hx,hax⟩)
    · have hz : ∀ i, A i = 0 := fun i => by ext; exact Subsingleton.elim _ _
      simp [D,W,hz]
    · exact common_exact A ha hx hax

theorem stability_of_gap (h : ∀ i, (A i).IsPositive)
    (gap : 1024 * (W A - D A) ≥ H A - D A) : Stability A := by
  unfold Stability
  intro ε hn hl
  have he : 0 ≤ ε := le_trans (sub_nonneg.mpr (D_le_H A)) gap
  have hd : 1 - ε ≤ D A := by unfold ε; linarith
  have hp : 0 < P A := (sub_pos.mpr hl).trans_le (hd.trans (D_le_P A))
  have hnorm := norm_stability A hn hd
  refine ⟨hnorm, ?_⟩
  obtain ⟨y,hy,ht⟩ := common_approx A h hp he hl
    ((mul_le_of_le_one_left (sub_pos.mpr hl).le ((P_le_H A).trans_eq hn)).trans hd)
  refine ⟨y,hy,fun i => ?_⟩
  have h₁ := (B A i).le_opNorm y
  rw [norm_B A hp, hy, mul_one] at h₁
  have h₂ : ‖A i y - B A i y‖ ≤ Real.sqrt ε := by
    have e : A i y - B A i y = ((‖A i‖ - 1 : ℝ) : 𝕜) • B A i y := by
      rw [recover A hp, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    rw [e, norm_smul, RCLike.norm_ofReal]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans (hnorm i)
  have h₃ := dist_triangle (A i y) (B A i y) y
  simp only [dist_eq_norm] at h₃
  linarith only [h₂, h₃, ht i]

end Four

namespace Four
variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

theorem word_amgm (T U V X : E →L[𝕜] E) :
    4 * ‖T * U * V * X‖ ≤ ‖T‖^4 + ‖U‖^4 + ‖V‖^4 + ‖X‖^4 := by
  linarith only [prod_bound T U V X, four_amgm ‖T‖ ‖U‖ ‖V‖ ‖X‖]

theorem pure_norm [CompleteSpace E] {T : E →L[𝕜] E} (h : T.IsPositive) :
    ‖T * T * T * T‖ = ‖T‖^4 := by
  have hs : star T = T := h.isSelfAdjoint
  have h₂ := CStarRing.norm_star_mul_self (x := T)
  rw [hs] at h₂
  have h₄ := CStarRing.norm_star_mul_self (x := T*T)
  rw [star_mul, hs, ← mul_assoc, h₂] at h₄
  rw [h₄]
  ring
end Four
