module

public import OneSymbol.Rate
public import Mathlib.Data.Finset.Max

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma

variable {n : ℕ} {α : Type} [Fintype α]

def above (w : α → ℝ) (C : α → Finset (Fin n)) (I : Finset (Fin n)) :=
  ∑ a, if I ⊆ C a then w a else 0

def residual (w : α → ℝ) (C : α → Finset (Fin n)) (I H : Finset (Fin n)) :=
  (∑ a, if I ⊆ C a ∧ C a \ I = H then w a else 0) / above w C I

theorem residual_tail (w : α → ℝ) (C : α → Finset (Fin n)) (I T : Finset (Fin n)) :
    (∑ H, if T ⊆ H then residual w C I H else 0) =
    (∑ a, if I ⊆ C a ∧ T ⊆ C a \ I then w a else 0) / above w C I := by
  unfold residual
  rw [← sum_filter, ← Finset.sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter, sum_eq_single (C a \ I)]
  · by_cases h : I ⊆ C a <;> by_cases ht : T ⊆ C a \ I <;> simp_all
  · intro H _ hH
    simp [Ne.symm hH]
  · simp

/-- A single step in either weighted extraction. Multiple records may
have the same image. The weights need not be normalized. -/
theorem extract (w : α → ℝ) (C : α → Finset (Fin n))
    (hw : ∀ a, 0 ≤ w a) (hm : 0 < ∑ a, w a) (R : ℝ) (hr : 0 < R) :
    ∃ I, (∑ a, w a) ≤ above w C I * R ^ I.card ∧ 0 < above w C I ∧
      IsProbW (residual w C I) ∧ IsSpreadW R (residual w C I) := by
  obtain ⟨I, _, maxI⟩ := exists_max_image univ (fun I => above w C I * R ^ I.card)
    ⟨∅, mem_univ _⟩
  have hscore : (∑ a, w a) ≤ above w C I * R ^ I.card := by
    simpa [above] using maxI ∅ (mem_univ _)
  have hi : 0 < above w C I :=
    pos_of_mul_pos_left (hm.trans_le hscore) (pow_pos hr _).le
  refine ⟨I, hscore, hi, ⟨?_, ?_⟩, ?_⟩
  · intro H
    exact div_nonneg (sum_nonneg fun a _ => ite_nonneg (hw a) le_rfl) hi.le
  · have e := residual_tail w C I ∅
    simp only [empty_subset, and_true, ite_true] at e
    exact e.trans (div_self hi.ne')
  intro T _
  rw [residual_tail]
  by_cases hd : Disjoint I T
  · have eq : ∀ a, I ⊆ C a ∧ T ⊆ C a \ I ↔ I ∪ T ⊆ C a := by
      intro a
      rw [union_subset_iff]
      exact and_congr_right fun _ => ⟨fun h => h.trans sdiff_subset, fun h x hx =>
        mem_sdiff.mpr ⟨h hx, disjoint_left.mp hd.symm hx⟩⟩
    simp_rw [eq]
    rw [div_mul_eq_mul_div, div_le_iff₀ hi, one_mul]
    apply le_of_mul_le_mul_right _ (pow_pos hr I.card)
    have h := maxI (I ∪ T) (mem_univ _)
    rw [card_union_of_disjoint hd, Nat.add_comm, pow_add, ← mul_assoc] at h
    exact h
  · have he : ∀ a, ¬ (I ⊆ C a ∧ T ⊆ C a \ I) := by
      intro a ha
      exact hd (disjoint_left.mpr fun _ hx ht => (mem_sdiff.mp (ha.2 ht)).2 hx)
    simp [he]

end OneSymbol
