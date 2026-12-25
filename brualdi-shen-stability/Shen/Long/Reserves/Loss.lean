module

public import Shen.Long.Reserves.Uniform

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset
variable {k n : ℕ} {A : Board (2*k) n} {G : Groups A} {p : Fin (2*k) × Fin (2*k)}

/-- Survivors outside the split set remain usable regardless of the
choice later made on the split columns. -/
def survivors (B S : Finset (Fin n)) (choice pick : Fin n → Fin (factors k)) :=
  (B \ S).filter fun v => choice v = pick v

theorem surviving_mass (B S : Finset (Fin n)) (choice pick : Fin n → Fin (factors k))
    (w : Fin n → Fin (factors k) → ℝ)
    (hw : ∀ v t, 0 ≤ w v t) (hn : ∀ v, ∑ t, w v t = 1)
    (hu : ∀ v ∉ S, ∀ t, w v t = if choice v = t then 1 else 0)
    (ht : ∑ v ∈ B, w v (pick v) = (reserve k : ℝ)) :
    reserve k ≤ (survivors B S choice pick).card + S.card := by
  have h : (reserve k : ℝ) ≤ (survivors B S choice pick).card + (S.card : ℝ) := calc
    _ = ∑ v ∈ B, w v (pick v) := ht.symm
    _ = (∑ v ∈ B \ S, w v (pick v)) + ∑ v ∈ B ∩ S, w v (pick v) := by
      rw [← sum_union (by simp [disjoint_left]; tauto : Disjoint (B \ S) (B ∩ S))]
      congr 1
      ext v
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    _ ≤ _ := by
      apply add_le_add
      · have he : ∑ v ∈ B \ S, w v (pick v) =
            ∑ v ∈ B \ S, if choice v = pick v then (1 : ℝ) else 0 := by
          exact sum_congr rfl fun v hv => hu v (mem_sdiff.mp hv).2 _
        rw [he,← sum_filter]
        simp [survivors]
      · calc
          _ ≤ ∑ _v ∈ B ∩ S, (1 : ℝ) := by
            refine sum_le_sum fun v _ => ?_
            exact (single_le_sum (f := w v) (fun i _ => hw v i) (mem_univ _)).trans (hn v).le
          _ ≤ _ := by
            simp only [sum_const,nsmul_eq_mul,mul_one]
            exact_mod_cast card_le_card (inter_subset_right (s₁ := B) (s₂ := S))
  exact_mod_cast h

theorem surviving_directions (C : ∀ v, Column G v) (S : Finset (Fin n))
    (choice : Fin n → Fin (factors k)) :
    Disjoint (survivors (G.group p) S choice (fun v => (C v).decrease))
      (survivors (G.group p) S choice (fun v => (C v).increase)) := by
  refine disjoint_left.mpr fun v hv hw => (C v).directions ?_
  exact (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2

end BrualdiShen.Long.Reserves
