module
public import Clique.Color

@[expose] public section
noncomputable section
open Finset
namespace Clique

open scoped Classical in
lemma collision {n a : ℕ} (ha : 0 < a) (V : Finset (Fin n)) :
    avg (fun c : Fin n → Fin a => if Set.InjOn c ↑V then (0:ℝ) else 1) ≤
      (V.card:ℝ)^2 / a := by
  let : NeZero a := ⟨ha.ne'⟩
  let g := fun (i j : Fin n) (c : Fin n → Fin a) =>
    if c i = c j then (1:ℝ) else 0
  have hg : ∀ i j c, 0 ≤ g i j c := by
    intro i j c
    unfold g
    split <;> simp
  have hsum : ∀ c : Fin n → Fin a,
      (if Set.InjOn c ↑V then (0:ℝ) else 1) ≤
      ∑ i ∈ V, ∑ j ∈ V.erase i, g i j c := by
    intro c
    split
    · exact sum_nonneg fun i _ => sum_nonneg fun j _ => hg i j c
    · rename_i h
      simp only [Set.InjOn, mem_coe] at h
      push Not at h
      obtain ⟨i,hi,j,hj,he,hn⟩ := h
      have h1 : 1 ≤ ∑ b ∈ V.erase i, g i b c := by
        simpa [g,he] using single_le_sum (f := fun b => g i b c)
          (fun b _ => hg i b c) (mem_erase.mpr ⟨Ne.symm hn,hj⟩)
      exact h1.trans (single_le_sum (f := fun b => ∑ j ∈ V.erase b, g b j c)
        (fun b _ => sum_nonneg fun j _ => hg b j c) hi)
  have hpair : ∀ i j, j ≠ i → avg (g i j) = 1 / (a:ℝ) := by
    intro i j hne
    have ho := overwrite ha i j hne (fun _ => (1:ℝ))
    have hc : avg (fun _ : Fin n → Fin a => (1:ℝ)) = 1 := by
      unfold avg
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one,div_self (by positivity)]
    exact ho.trans (by rw [hc,mul_one])
  calc
    _ ≤ avg (fun c => ∑ i ∈ V, ∑ j ∈ V.erase i, g i j c) :=
      div_le_div_of_nonneg_right (sum_le_sum fun c _ => hsum c) (by positivity)
    _ = ∑ i ∈ V, ∑ j ∈ V.erase i, avg (g i j) := by
      unfold avg
      rw [sum_comm,sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm,sum_div]
    _ ≤ ∑ _i ∈ V, ∑ _j ∈ V, 1 / (a:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      refine (sum_congr rfl (fun j hj => hpair i j (mem_erase.mp hj).1)).le.trans ?_
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simp; ring
end Clique
