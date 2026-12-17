module

public import Threewise.Stages

public section
namespace Threewise
open Real

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset (Finset (Fin n)),
      Intersects A → Regular A → Increasing A → Bound A c := by
  obtain ⟨L,hL,h⟩ := deficit
  refine ⟨1/(4000*L),by positivity,?_⟩
  intro n _ A ha hr hu
  unfold Bound
  by_cases hA : A.card = 0
  · rw [hA,Nat.cast_zero]
    positivity
  have hpos : (0:ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hA
  have hd : 0 < dens (A.map bits) := by rw [encode_dens]; positivity
  have he := h _ (encode_up hu) (encode_common ha) (encode_bias hr) hd
  rw [encode_dens, log_div hpos.ne' (by positivity), log_pow] at he
  have ht : 1/(4000*L) * (n:ℝ)^(1/21:ℝ) ≤ - (log A.card - n*log 2) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0 < 4000*L)]
    linarith
  rw [← log_le_log_iff hpos (by positivity), log_rpow (by norm_num)]
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [ht,mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 1/(4000*L) * (n:ℝ)^(1/21:ℝ) by positivity)]

theorem lift_symmetric {n : ℕ} {A : Finset (Finset (Fin n))} {c : ℝ}
    (h : ∀ B : Finset (Finset (Fin n)), Intersects B → Regular B → Increasing B → Bound B c)
    (ha : Intersects A) (hs : Symmetric A) : Bound A c := by
  have sub : A ⊆ closure A := fun x hx => mem_closure.mpr ⟨x,hx,Finset.Subset.refl _⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card sub))
    (h _ (inter_closure ha) (regular_closure hs) inc_closure)

end Threewise
