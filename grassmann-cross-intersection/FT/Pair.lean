module

public import FT.PairEstimate
public import FT.Shadow

@[expose] public section

/-! A deficit slot can be enlarged to test a prescribed minimum intersection. -/
open Module Finset
open scoped Classical
namespace FT
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k l : ℕ}

theorem pair_ratio_bound (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hk : 0 < k) (hl : 0 < l) (_hkn : k < finrank K V) (hln : l < finrank K V)
    {t : ℕ} (ht : 2 ≤ t) (htl : t ≤ l) (htn : l-t+1 ≤ finrank K V - k)
    (hf : ratio F ≤ 1)
    (hc : ∀ A ∈ F, ∀ B ∈ G, t ≤ finrank K (A.val ⊓ B.val : Submodule K V)) :
    ratio F * ratio G * (Fintype.card K : ℝ)^(2*(t-1)) ≤ 1 := by
  let j := finrank K V - (l-t+1)
  have hj : k ≤ j := by unfold j; omega
  have hn : j < finrank K V := by unfold j; omega
  have hs := ratio_le_shadow F hk hj hn
  rw [min_eq_left hf] at hs
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (ratio_nonneg G)) (by positivity))
  have hd : j+l = finrank K V + (t-1) := by unfold j; omega
  apply no_joins _ _ (hk.trans_le hj) hl hn hln (by omega) hd
  intro A ha B hb h
  obtain ⟨C,hC,hCA⟩ := (mem_shadow _ _).mp ha
  have hh := (hc C hC B hb).trans (Submodule.finrank_mono (inf_le_inf_right B.val hCA))
  have he := Submodule.finrank_sup_add_finrank_inf_eq A.val B.val
  rw [A.property, B.property,h, finrank_top] at he
  omega

end FT
