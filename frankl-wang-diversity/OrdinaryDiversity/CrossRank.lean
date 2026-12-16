module

public import OrdinaryDiversity.Inclusion

@[expose] public section

/-! Singular values of inclusion between two arbitrary ranks of the Johnson
scheme. We compare containment indicators on the two slices. The transpose
is simplest on avoidance indicators, which agree with containment modulo
lower levels up to a sign by Möbius inversion. -/

open Finset Matrix
noncomputable section
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k t j : ℕ} {v : Vec α k}

theorem inc_contains (T : Finset α) (hj : #T ≤ k) (t : ℕ) :
    inc α k t *ᵥ T.containsVec k =
    ((t - #T).choose (k - #T) : ℝ) • T.containsVec t := by
  ext B
  have e : (inc α k t *ᵥ T.containsVec k) B =
      (#{A : Rank α k | T ⊆ A.val ∧ A.val ⊆ B.val} : ℝ) := by
    rw [mulVec,dotProduct,← sum_boole]
    apply sum_congr rfl
    intro A _
    simp only [inc,of_apply,containsVec_apply]
    split_ifs <;> simp_all
  rw [e,Set.powersetCard.card_filter_val _ (fun A => T ⊆ A ∧ A ⊆ B.val)]
  have r : (univ.powersetCard k).filter (fun A => T ⊆ A ∧ A ⊆ B.val) =
      (B.val.powersetCard k).filter (fun A => T ⊆ A) := by
    ext; simp; tauto
  rw [r,Pi.smul_apply,smul_eq_mul,containsVec_apply]
  split
  · next h => rw [card_filter_powersetCard_subset _ _ _ h hj,B.property,mul_one]
  next h =>
    have z : (B.val.powersetCard k).filter (fun A => T ⊆ A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨g,f⟩ := mem_filter.mp ha
      exact h (f.trans (mem_powersetCard.mp g).1)
    simp [z]

theorem inc_transpose_avoid (T : Finset α) (hk : k ≤ t) :
    (inc α k t)ᵀ *ᵥ avoidVec T t =
    ((Fintype.card α - #T - k).choose (t-k) : ℝ) • avoidVec T k := by
  ext A
  have e : ((inc α k t)ᵀ *ᵥ avoidVec T t) A =
      (#{B : Rank α t | A.val ⊆ B.val ∧ B.val ⊆ Tᶜ} : ℝ) := by
    rw [mulVec,dotProduct,← sum_boole]
    apply sum_congr rfl
    intro B _
    simp only [inc,transpose_apply,of_apply,avoidVec]
    split_ifs <;> simp_all
  rw [e,Set.powersetCard.card_filter_val _ (fun B => A.val ⊆ B ∧ B ⊆ Tᶜ)]
  have r : (univ.powersetCard t).filter (fun B => A.val ⊆ B ∧ B ⊆ Tᶜ) =
      (Tᶜ.powersetCard t).filter (fun B => A.val ⊆ B) := by
    ext; simp; tauto
  rw [r,Pi.smul_apply,smul_eq_mul,avoidVec]
  split
  · next h => rw [card_filter_powersetCard_subset _ _ _ h (by rw [A.property]; exact hk),
      A.property,card_compl,mul_one]
  next h =>
    have z : (Tᶜ.powersetCard t).filter (fun B => A.val ⊆ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨g,f⟩ := mem_filter.mp hb
      exact h (f.trans (mem_powersetCard.mp g).1)
    simp [z]

theorem inc_mem (hv : v ∈ space α k j) (hj : j ≤ k) (t : ℕ) :
    inc α k t *ᵥ v ∈ space α t j := by
  let M := (inc α k t).mulVecLin
  have h : space α k j ≤ (space α t j).comap M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,rfl⟩
    change inc α k t *ᵥ T.val.containsVec k ∈ space α t j
    rw [inc_contains _ (by rw [T.property]; exact hj)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T,rfl⟩)
  exact h hv

theorem inc_dot (T : Finset α) (hk : k ≤ t)
    (h : ∀ l < #T, ∀ w ∈ space α k l, v ⬝ᵥ w = 0) :
    (inc α k t *ᵥ v) ⬝ᵥ T.containsVec t =
    ((Fintype.card α - #T - k).choose (t-k) : ℝ) * (v ⬝ᵥ T.containsVec k) := by
  induction hj : #T using Nat.strong_induction_on generalizing T with
  | h j ih =>
    subst j
    have h' : ∀ l < #T, ∀ w ∈ space α t l, (inc α k t *ᵥ v) ⬝ᵥ w = 0 := by
      intro l hl w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨S,rfl⟩ := hx
        have g : #S.val < #T := by rw [S.property]; exact hl
        rw [ih _ g S.val (fun i hi => h i (hi.trans g)) rfl]
        rw [h l hl _ (Submodule.subset_span ⟨S,rfl⟩),mul_zero]
      | zero => simp
      | add x y _ _ a b => rw [dotProduct_add,a,b,zero_add]
      | smul c x _ a => rw [dotProduct_smul,a,smul_zero]
    apply mul_left_cancel₀ (show (-1 : ℝ)^#T ≠ 0 by positivity)
    rw [← avoid_dot T h',mul_left_comm,← avoid_dot T h]
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,inc_transpose_avoid T hk,
      smul_dotProduct,smul_eq_mul,dotProduct_comm]

theorem Level.avg_level (hv : Level j v) (hj : j ≤ k) (hk : k ≤ t) :
    Level j (avg t v) := by
  refine ⟨Submodule.smul_mem _ _ (inc_mem hv.1 hj t),?_⟩
  intro l hl w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S,rfl⟩ := hx
    rw [avg,smul_dotProduct,inc_dot S.val hk (fun i hi =>
      hv.2 i (by rw [S.property] at hi; omega))]
    rw [hv.2 l hl _ (Submodule.subset_span ⟨S,rfl⟩),mul_zero,smul_zero]
  | zero => simp
  | add x y _ _ a b => rw [dotProduct_add,a,b,zero_add]
  | smul c x _ a => rw [dotProduct_smul,a,smul_zero]

theorem Level.inc_norm (hv : Level j v) (hj : j ≤ k) (hk : k ≤ t) :
    (inc α k t *ᵥ v) ⬝ᵥ (inc α k t *ᵥ v) =
    ((t-j).choose (k-j) : ℝ) * ((Fintype.card α-j-k).choose (t-k) : ℝ) * (v ⬝ᵥ v) := by
  suffices ∀ w ∈ space α k j, (inc α k t *ᵥ v) ⬝ᵥ (inc α k t *ᵥ w) =
      ((t-j).choose (k-j) : ℝ) * ((Fintype.card α-j-k).choose (t-k) : ℝ) * (v ⬝ᵥ w) from
    this v hv.1
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S,rfl⟩ := hx
    rw [inc_contains _ (by rw [S.property]; exact hj),dotProduct_smul,
      inc_dot S.val hk (by rw [S.property]; exact hv.2),S.property,smul_eq_mul,mul_assoc]
  | zero => simp
  | add x y _ _ a b => rw [mulVec_add,dotProduct_add,a,b,dotProduct_add,mul_add]
  | smul c x _ a => rw [mulVec_smul,dotProduct_smul,a,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

private theorem bin_shift {m : ℕ} (hj : j ≤ k) (hk : k ≤ m) :
    ((m-j).choose (k-j) : ℝ) = (m.choose k : ℝ) * k.choose j / m.choose j := by
  have hp : (0:ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hk)
  rw [eq_div_iff hp.ne',mul_comm]
  exact_mod_cast (Nat.choose_mul (n := m) hj).symm

theorem ratio_eq_choose_div {m : ℕ} (hj : j ≤ k) (hm : 2*k ≤ m) :
    ratio m k j = (k.choose j : ℝ) / (m-k).choose j := by
  have hp : (0:ℝ) < (m-k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [ratio,bin_shift hj (by omega)]
  field_simp

private theorem inc_const {m : ℕ} (hj : j ≤ k) (hk : k ≤ t) (hm : 2*t ≤ m) (z : ℝ) :
    (t.choose k : ℝ)⁻¹ * ((t.choose k : ℝ)⁻¹ *
      (((t-j).choose (k-j) : ℝ) * ((m-j-k).choose (t-k) : ℝ) * z)) / m.choose t =
    ratio m k j / ratio m t j * (z / m.choose k) := by
  have e : ((m-k).choose (m-t) : ℝ) = (m.choose t : ℝ) * t.choose k / m.choose k := by
    rw [Nat.choose_symm_of_eq_add (show m-k=m-t+(t-k) by omega),bin_shift hk (by omega)]
  have h₁ : (0:ℝ) < t.choose k := by exact_mod_cast Nat.choose_pos hk
  have h₂ : (0:ℝ) < m.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  rw [ratio_eq_choose_div hj (by omega),ratio_eq_choose_div (hj.trans hk) hm,
    show m-j-k=m-k-j by omega,Nat.choose_symm_of_eq_add (show m-k-j=t-k+(m-t-j) by omega),
    bin_shift hj hk,bin_shift (show j ≤ m-t by omega) (show m-t ≤ m-k by omega),e]
  field_simp

theorem Level.avg_norm (hv : Level j v) (hj : j ≤ k) (hk : k ≤ t) (hm : 2*t ≤ Fintype.card α) :
    (avg t v ⬝ᵥ avg t v) / ((Fintype.card α).choose t : ℝ) =
    ratio (Fintype.card α) k j / ratio (Fintype.card α) t j *
      ((v ⬝ᵥ v) / ((Fintype.card α).choose k : ℝ)) := by
  rw [avg,smul_dotProduct,dotProduct_smul,hv.inc_norm hj hk,smul_eq_mul,smul_eq_mul]
  exact inc_const hj hk hm _

theorem Level.avg_cs (hv : Level j v) (hj : j ≤ k) (hk : k ≤ t) (hm : 2*t ≤ Fintype.card α)
    (w : Vec α t) :
    ((avg t v ⬝ᵥ w) / ((Fintype.card α).choose t : ℝ))^2 ≤
    ((-1:ℝ)^j * ratio (Fintype.card α) k j) / ((-1:ℝ)^j * ratio (Fintype.card α) t j) *
      ((v ⬝ᵥ v) / ((Fintype.card α).choose k : ℝ)) *
      ((w ⬝ᵥ w) / ((Fintype.card α).choose t : ℝ)) := by
  rw [mul_div_mul_left _ _ (by positivity : (-1:ℝ)^j ≠ 0),← hv.avg_norm hj hk hm,
    div_pow,div_mul_div_comm,← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ (avg t v) w

end FranklWang.Slice
