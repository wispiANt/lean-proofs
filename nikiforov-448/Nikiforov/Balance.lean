module

public import Nikiforov.Classes

public section
open Finset SimpleGraph
open scoped Classical
namespace Nikiforov.Balanced
variable {n r : ℕ} {p : ℝ}

theorem sizes_update (c : Fin n → Fin r) (i : Fin n) (b : Fin r) (hne : c i ≠ b) :
    sizes (Function.update c i b) = shift (sizes c) (c i) b 1 := by
  have hs (d : Fin n → Fin r) (k : Fin r) :
      sizes d k = ∑ j, if d j = k then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [sizes]
  ext k
  rw [hs, shift, hs, ← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => if c j = k then (1:ℝ) else 0) (mem_univ i)]
  have h : ∑ j ∈ univ.erase i, (if Function.update c i b j = k then (1:ℝ) else 0) =
      ∑ j ∈ univ.erase i, (if c j = k then (1:ℝ) else 0) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h,Function.update_self]
  by_cases h₁ : k = c i
  · subst k; simp [hne.symm]
  by_cases h₂ : k = b
  · subst k; simp [hne,hne.symm]
  simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]

theorem maximal_sizes (hn : r ≤ n) (hp : 2 < p) (c : Fin n → Fin r)
    (hm : ∀ d : Fin n → Fin r, energy p (complete d) ≤ energy p (complete c)) :
    ∀ a b, sizes c a ≤ sizes c b + 1 := by
  intro a b
  by_contra! h
  have hgap : sizes c b + 2 * 1 ≤ sizes c a := by
    unfold sizes at *
    norm_cast at h ⊢
  have hne : a ≠ b := by rintro rfl; linarith
  have hpos : 0 < sizes c a := by linarith [show 0 ≤ sizes c b from Nat.cast_nonneg _]
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  have he : c i = a := (mem_filter.mp hi).2
  have hle := hm (Function.update c i b)
  have hp' : 0 < p := by linarith
  rw [complete_energy _ hn hp', complete_energy _ hn hp',
    sizes_update c i b (he ▸ hne), he] at hle
  exact (move (sizes c) a b (fun _ => Nat.cast_nonneg _) hp zero_lt_one hgap).not_ge hle

theorem maximal_iso (hr : 0 < r) (hn : r ≤ n) (hp : 2 < p) (c : Fin n → Fin r)
    (hm : ∀ d : Fin n → Fin r, energy p (complete d) ≤ energy p (complete c)) :
    Nonempty (complete c ≃g turanGraph n r) := by
  exact iso_of_sizes hr hn c (maximal_sizes hn hp c hm)

/-- Sharp comparison for all complete multipartite graphs with at most r parts. -/
theorem balanced (hr : 0 < r) (hn : r ≤ n) (hp : 2 < p) : BalancedBound n r p := by
  intro G hf hparts
  obtain ⟨c,rfl⟩ := represent hf hparts
  obtain ⟨d,_,hd⟩ := exists_max_image univ (fun d : Fin n → Fin r => energy p (complete d))
    ⟨c,mem_univ _⟩
  have hm (e : Fin n → Fin r) : energy p (complete e) ≤ energy p (complete d) :=
    hd e (mem_univ _)
  have he := energy_iso p (maximal_iso hr hn hp d hm).some
  refine ⟨(hm c).trans he.le, fun h => ?_, fun h => energy_iso p h.some⟩
  exact maximal_iso hr hn hp c (fun e => (hm e).trans (he.trans h.symm).le)

end Nikiforov.Balanced
