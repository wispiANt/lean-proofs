module

/- Final assembly of the Kato square root theorem. -/
public import Kato.Sqrt
public import Kato.Carleson

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

noncomputable section

namespace Kato

variable {n : ℕ}

theorem isMaxAccretive_iff (T : L2 n →ₗ.[ℂ] L2 n) : IsMaxAccretive T ↔ T.IsMaximalAccretive := by
  rw [LinearPMap.isMaximalAccretive_iff]
  refine and_congr (forall_congr' fun x => ?_) Iff.rfl
  rw [← inner_conj_symm, Complex.conj_re]; rfl

theorem isSqrt_iff (R L : L2 n →ₗ.[ℂ] L2 n) : IsSqrt R L ↔ IsSqrtOp R L :=
  and_congr (isMaxAccretive_iff R) Iff.rfl

/-- The integral in `IsDivFormOperator` is the inner product of `L²(ℝⁿ; ℂⁿ)`. -/
theorem integral_form {lam Lam : ℝ} {A : E n → Matrix (Fin n) (Fin n) ℂ}
    {a : Coeff (L2V n) lam Lam} (ha : ∀ F : L2V n, ∀ᵐ x, (a.M F x).ofLp = A x *ᵥ (F x).ofLp)
    (F G : L2V n) :
    ∫ x, ∑ i, (A x *ᵥ (F x).ofLp) i * conj (G x i) = ⟪G, a.M F⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((ha F).mono fun x hx => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hx]

theorem isDivFormOperator_iff {lam Lam : ℝ} {A : E n → Matrix (Fin n) (Fin n) ℂ}
    {a : Coeff (L2V n) lam Lam} (ha : ∀ F : L2V n, ∀ᵐ x, (a.M F x).ofLp = A x *ᵥ (F x).ofLp)
    (L : L2 n →ₗ.[ℂ] L2 n) : IsDivFormOperator A L ↔ L = (sys n).op a := by
  have hmax := (sys n).isMaximalAccretive_op a
  constructor
  · rintro ⟨hL, hrep⟩
    refine ((isMaxAccretive_iff L).1 hL).eq_of_le hmax.re_inner_nonneg
      (LinearPMap.le_of_le_graph ?_)
    rintro ⟨x, y⟩ hxy
    obtain ⟨u, rfl, rfl⟩ := L.mem_graph_iff.1 hxy
    obtain ⟨G, hG, h⟩ := hrep u
    obtain ⟨U, hU, rfl⟩ := exists_sys hG
    refine ((sys n).mem_graph_op_iff a).2 ⟨U, hU, fun v => ?_⟩
    rw [← inner_conj_symm, ← integral_form ha, ← h _ _ (sys_isWeakGradient v), inner_conj_symm]
  · rintro rfl
    refine ⟨(isMaxAccretive_iff _).2 hmax, fun u => ?_⟩
    obtain ⟨U, hU, h⟩ := ((sys n).mem_graph_op_iff a).1 (((sys n).op a).mem_graph u)
    refine ⟨(sys n).D U, hU ▸ sys_isWeakGradient U, fun v Gv hv => ?_⟩
    obtain ⟨W, rfl, rfl⟩ := exists_sys hv
    rw [integral_form ha, ← inner_conj_symm, ← h W, inner_conj_symm]

theorem range_sys (n : ℕ) : Set.range (sys n).j = H1 n := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, sys_isWeakGradient x⟩
  · rintro ⟨G, hG⟩
    obtain ⟨x, hx, -⟩ := exists_sys hG
    exact ⟨x, hx⟩

/-- **The Kato square root theorem** (AHLMT 2002, Theorem 1.4). -/
theorem kato_square_root : KatoStatement := by
  intro n hn lam Lam hlam hle
  obtain ⟨C, hC⟩ := square_bound n hn hlam hle
  obtain ⟨C', hC', hK⟩ := kato_of_square (V := H1g n) (H := L2 n) (K := L2V n) lam Lam C
  refine ⟨C', hC', fun A hA => ?_⟩
  obtain ⟨a, ha⟩ := exists_coeff hlam hle hA
  have hm : IsMult a := ⟨A, hA, ha⟩
  have hD := sys_D_eq_zero (n := n) hn
  refine ⟨⟨_, (isDivFormOperator_iff ha _).2 rfl, fun L hL => (isDivFormOperator_iff ha L).1 hL⟩,
    fun L hL => ?_⟩
  obtain rfl := (isDivFormOperator_iff ha L).1 hL
  constructor
  · simp only [isSqrt_iff]
    refine existsUnique_isSqrtOp ((sys n).isMaximalAccretive_op a) fun x hx => ?_
    obtain ⟨U, hU, h⟩ := ((sys n).mem_graph_op_iff a).1 (((sys n).op a).mem_graph x)
    have h0 := h U
    rw [hx, inner_zero_left] at h0
    have hlow := a.low ((sys n).D U)
    rw [h0, Complex.zero_re] at hlow
    have : ‖(sys n).D U‖ ^ 2 ≤ 0 := by
      by_contra hc
      exact absurd hlow (not_le.2 (mul_pos hlam (not_le.1 hc)))
    have hz : (sys n).D U = 0 := by simpa using le_antisymm this (sq_nonneg _)
    rw [← hU, hD U hz, map_zero]
  · intro R hR
    obtain ⟨hdom, hest⟩ := hK (sys n) a hD (hC a hm) (hC a.adj hm.adj) R ((isSqrt_iff _ _).1 hR)
    refine ⟨hdom.trans (range_sys n), fun u G hG => ?_⟩
    obtain ⟨U, hU, rfl⟩ := exists_sys hG
    exact hest u U hU

end Kato
