module

public import CancellativeFive.Reduction

@[expose] public section

namespace CancellativeFive

open Finset Weighted
variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- Vertices that may use the same colour. -/
def Together (H : Finset (Finset (Fin n))) (i j : Fin n) : Prop :=
  ∀ E ∈ H, i ∈ E → j ∈ E → i = j

theorem Together.symm {i j : Fin n} (h : Together H i j) : Together H j i :=
  fun E he hj hi => (h E he hi hj).symm

private def clone (i j : Fin n) (k : Fin n) : ℕ :=
  if k = i then 0 else if k = j then 2 else 1

private theorem clone_sum {i j : Fin n} (h : i ≠ j) : ∑ k, clone i j k = n := by
  have eq (k : Fin n) : clone i j k + (if k = i then 1 else 0) =
      1 + (if k = j then 1 else 0) := by
    unfold clone
    split_ifs <;> simp_all
  have he := sum_congr (s₁ := univ) rfl (fun k _ => eq k)
  simp [sum_add_distrib] at he
  omega

private theorem clone_prod {i j : Fin n} (E : Finset (Fin n)) :
    ∏ k ∈ E, clone i j k = if i ∈ E then 0 else if j ∈ E then 2 else 1 := by
  by_cases hi : i ∈ E
  · rw [ite_eq_left hi]; exact prod_eq_zero hi (by simp [clone])
  rw [ite_eq_right hi]
  have h (k) (hk : k ∈ E) : k ≠ i := fun e => hi (e ▸ hk)
  by_cases hj : j ∈ E
  · rw [ite_eq_left hj, prod_eq_single_of_mem j hj (fun k hk hn => by simp [clone, h k hk, hn])]
    simp [clone, h j hj]
  rw [ite_eq_right hj]
  exact prod_eq_one fun k hk => by simp [clone, h k hk, show k ≠ j from fun e => hj (e ▸ hk)]

/-- Compare the simultaneous double clone and both reverse single clones.
Their total contribution is at least three on each edge, and four on
any edge witnessing failure of transitivity. -/
theorem Together.trans (hs : StrictAt n) (hc : Valid H) (he : H.card = P n)
    {i j k : Fin n} (hij : Together H i j) (hjk : Together H j k) : Together H i k := by
  intro E hE hi hk
  by_contra hik
  have ij : i ≠ j := fun e => hik (e.trans (hjk E hE (e ▸ hi) hk))
  have kj : k ≠ j := fun e => hik ((hij E hE hi (e ▸ hk)).trans e.symm)
  let a := fun v => if v = i ∨ v = k then 0 else if v = j then 3 else (1 : ℕ)
  have sa : ∑ v, a v = n := by
    have eq (v : Fin n) : a v + (if v = i then 1 else 0) + (if v = k then 1 else 0) =
        1 + (if v = j then 2 else 0) := by
      unfold a
      split_ifs <;> simp_all
    have e := sum_congr (s₁ := univ) rfl (fun v _ => eq v)
    simp [sum_add_distrib] at e
    omega
  have pa (F : Finset (Fin n)) : ∏ v ∈ F, a v =
      if i ∈ F ∨ k ∈ F then 0 else if j ∈ F then 3 else 1 := by
    split
    next h =>
      rcases h with h|h
      · exact prod_eq_zero h (by simp [a])
      · exact prod_eq_zero h (by simp [a])
    next h =>
      have hn (v) (hv : v ∈ F) : ¬ (v = i ∨ v = k) := by
        rintro (rfl|rfl) <;> simp_all
      split
      next hj =>
        rw [prod_eq_single_of_mem j hj (fun v hv h => by simp [a, hn v hv, h])]
        simp [a, hn j hj]
      next hj => exact prod_eq_one fun v hv => by simp [a, hn v hv, show v ≠ j from fun e => hj (e ▸ hv)]
  have gt : (∑ _ ∈ H, 3) < ival H a + ival H (clone j i) + ival H (clone j k) := by
    unfold ival
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_lt_sum
    · intro F hF
      have p := fun h h' => ij (hij F hF h h')
      have q := fun h h' => kj (hjk.symm F hF h h')
      rw [pa, clone_prod, clone_prod]
      split_ifs <;> first | omega | tauto
    · have hj : j ∉ E := fun h => ij (hij E hE hi h)
      exact ⟨E,hE,by simp [pa, clone_prod, hi, hk, hj]⟩
  simp only [sum_const, smul_eq_mul, he] at gt
  have hn : 1 ≤ n := by have := i.isLt; omega
  have ub (b) (hb : ∑ v, b v = n) := weighted_integer_upper hs hn (H := H) (a := b) ⟨hc,hb⟩
  have := ub a sa
  have := ub _ (clone_sum ij.symm)
  have := ub _ (clone_sum kj.symm)
  omega

end CancellativeFive
