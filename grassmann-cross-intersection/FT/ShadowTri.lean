module

public import FT.ShadowOps
public import FT.CountsFlags

@[expose] public section

/-! Triangularization of the one-step shadow operator (informal-proof.md Appendix C). -/
noncomputable section
open Module Finset
open scoped Classical

namespace FT.Shadow
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k j : ℕ}

local notation "Q" => qnum (Fintype.card K)
local notation "N" => finrank K V

theorem card_inside (A : Gr K V (k+1)) :
    ((inside k A.val).card : ℝ) = Q (k+1) := by
  simpa [inside, A.property] using hyperplanes_card A.val ⊥ bot_le A.property.symm

theorem card_star (B : Gr K V k) :
    ((star (k+1) B.val).card : ℝ) = Q (N-k) := by
  rw [extensions_card _ (by rw [B.property]), B.property]

theorem adjoint (f : Gr K V k → ℝ) (g : Gr K V (k+1) → ℝ) :
    ip (up k f) g = ip f (down k g) := by
  have he := edges (1 : Gr K V k → ℝ) (1 : Gr K V (k+1) → ℝ)
  simp only [Pi.one_apply, sum_const, nsmul_eq_mul, mul_one, card_inside, card_star, card_univ] at he
  rw [ip_comm f]
  simp only [ip, avg, up_apply, down_apply, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [edges]
  rw [mul_assoc, mul_assoc, ← mul_inv, ← mul_inv, mul_comm (Q _), mul_comm (Q _), he]

theorem up_one (k : ℕ) : up k (1 : Gr K V k → ℝ) = 1 := by
  have hp := qnum_pos (show 1 < (Fintype.card K : ℝ) by linarith [card_ge_two K])
    (Nat.succ_pos k)
  ext A
  simp [up_apply, card_inside, hp.ne']

theorem down_one (hk : k < N) : down k (1 : Gr K V (k+1) → ℝ) = 1 := by
  have hp := qnum_pos (show 1 < (Fintype.card K : ℝ) by linarith [card_ge_two K])
    (Nat.sub_pos_of_lt hk)
  ext B
  simp [down_apply, card_star, hp.ne']

theorem up_inc (S : Submodule K V) (k : ℕ) :
    up k (inc k S) = (Q (k+1-finrank K S) / Q (k+1)) • inc (k+1) S := by
  ext A
  by_cases h : S ≤ A.val
  · rw [up_apply]
    simp only [inc, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Pi.smul_apply, h,
      ite_true, smul_eq_mul, inside, filter_filter]
    have he := hyperplanes_card A.val S h A.property.symm
    rw [A.property] at he
    simpa [and_comm] using congrArg (fun x => x / Q (k+1)) he
  · have he (B : Gr K V k) (hB : B ∈ inside k A.val) : inc k S B = 0 :=
      ite_eq_right (fun hh => h (le_trans hh (mem_filter.mp hB).2))
    rw [up_apply, sum_eq_zero he]
    simp [inc, h]

theorem down_inc (hk : k < N) (S : Submodule K V) (hS : finrank K S = j+1) :
    down k (inc (k+1) S) = (1-Q (j+1) / Q (N-k)) • inc k S +
      (Q (N-k))⁻¹ • ∑ T ∈ inside j S, inc k T.val := by
  have hp := qnum_pos (show 1 < (Fintype.card K : ℝ) by linarith [card_ge_two K])
    (Nat.sub_pos_of_lt hk)
  ext B
  simp only [down_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_apply]
  by_cases h : S ≤ B.val
  · have hu (A : Gr K V (k+1)) (ha : A ∈ star (k+1) B.val) : inc (k+1) S A = 1 :=
      ite_eq_left (h.trans (mem_filter.mp ha).2)
    have hl (T : Gr K V j) (ht : T ∈ inside j S) : inc k T.val B = 1 :=
      ite_eq_left ((mem_filter.mp ht).2.trans h)
    rw [sum_congr rfl hu, sum_congr rfl hl, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_star, card_inside (⟨S,hS⟩ : Gr K V (j+1)), show inc k S B = 1 from ite_eq_left h]
    field_simp
    ring
  · rw [count_off S hS B h, show inc k S B = 0 from ite_eq_right h]
    ring

def multiplier (q : ℝ) (n k j : ℕ) : ℝ :=
  qnum q (k-j) / qnum q (k+1) * (1 - qnum q (j+1) / qnum q (n-k))

def T (k : ℕ) : (Gr K V k → ℝ) →ₗ[ℝ] (Gr K V k → ℝ) :=
  (down k).comp (up k)

theorem T_inc (hk : k < N) (S : Submodule K V) (hS : finrank K S = j+1) :
    T k (inc k S) - multiplier (Fintype.card K) N k j • inc k S ∈ layer K V k j := by
  rw [T, LinearMap.comp_apply, up_inc, map_smul, down_inc hk S hS,
    hS, Nat.add_sub_add_right, smul_add, smul_smul, multiplier, add_sub_cancel_left]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  exact fun t _ => inc_mem_layer k t.property.le

theorem preserves (hk : k < N) (j : ℕ) (f : Gr K V k → ℝ) (hf : f ∈ layer K V k j) :
    T k f ∈ layer K V k j := by
  induction hf using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨S,hS,rfl⟩ := he
    cases h : finrank K S with
    | zero =>
      rw [Submodule.finrank_eq_zero.mp h, inc_bot, T, LinearMap.comp_apply, up_one, down_one hk]
      exact one_mem_layer
    | succ l =>
      have hmem := layer_mono (show l ≤ j by omega) (T_inc hk S h)
      exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (inc_mem_layer k hS))).mp hmem
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem multiplier_le {q : ℝ} {n : ℕ} (hq : 1 < q) (hk : k < n) (hj : j < k) :
    multiplier q n k j ≤ multiplier q n k 0 := by
  have hkn := qnum_pos hq (Nat.sub_pos_of_lt hk)
  have hp := qnum_pos hq (Nat.succ_pos k)
  have h₁ : 0 ≤ 1 - qnum q 1 / qnum q (n-k) :=
    sub_nonneg.mpr ((div_le_one hkn).mpr (qnum_mono hq (by omega)))
  unfold multiplier
  rw [Nat.sub_zero, Nat.zero_add]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_pos (qnum_pos hq (Nat.sub_pos_of_lt hj)) hp).le)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (qnum_mono hq (Nat.sub_le k j)) hp.le) h₁)
  exact sub_le_sub_left (div_le_div_of_nonneg_right (qnum_mono hq (by omega)) hkn.le) 1

theorem up_bound (hk : k < N) (f : Gr K V k → ℝ) (hf : avg f = 0) :
    ip (up k f) (up k f) ≤ multiplier (Fintype.card K) N k 0 * ip f f := by
  rw [adjoint]
  apply layer_bound _ (T k) _ _ 0 _ f (centered_orthogonal hf)
  · intro f g
    rw [ip_comm, T, LinearMap.comp_apply, LinearMap.comp_apply, ← adjoint, ip_comm, adjoint]
  · exact fun j _ => preserves hk j
  · intro j hj _
    exact ⟨_, multiplier_le (by linarith [card_ge_two K]) hk hj, T_inc hk⟩

end FT.Shadow
