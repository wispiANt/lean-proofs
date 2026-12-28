module

public import FixedProof.Step.Count

@[expose] public section

/-! Double counting of the exchange of one label. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d : ℕ}

/-- If every set with `G` has at least `α` exchanges of a label of `P` for a label of `Q`, all of them lead to `G'`, and every set with `G'`
arises from at most `β` exchanges, then `α pr G ≤ β pr G'`. -/
theorem pr_exchange {P Q : Finset (Fin n)} {G G' : Finset (Fin n) → Prop} {α β : ℝ}
    (h1 : ∀ X, X.card = d → G X → α ≤ ((X ∩ P).card : ℝ) * (Q \ X).card)
    (h2 : ∀ X, X.card = d → G X → ∀ x ∈ P, ∀ y ∈ Q, x ∈ X → y ∉ X → G' (insert y (X.erase x)))
    (h3 : ∀ X, X.card = d → G' X → ((P \ X).card : ℝ) * (X ∩ Q).card ≤ β) : α * pr n d G ≤ β * pr n d G' := by
  classical
  unfold pr
  rw [← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let A := univ.filter fun X : Finset (Fin n) => X.card = d ∧ G X
  let B := univ.filter fun X : Finset (Fin n) => X.card = d ∧ G' X
  let U := A.sigma fun X => (X ∩ P) ×ˢ (Q \ X)
  let V := B.sigma fun X => (P \ X) ×ˢ (X ∩ Q)
  have cU : (U.card : ℝ) = ∑ X ∈ A, ((X ∩ P).card : ℝ) * (Q \ X).card := by
    simp only [U, card_sigma, card_product]; push_cast; rfl
  have cV : (V.card : ℝ) = ∑ X ∈ B, ((P \ X).card : ℝ) * (X ∩ Q).card := by
    simp only [V, card_sigma, card_product]; push_cast; rfl
  have UV : U.card ≤ V.card := by
    refine card_le_card_of_injOn (fun p => ⟨insert p.2.2 (p.1.erase p.2.1), p.2⟩) ?_ ?_
    · rintro ⟨X, x, y⟩ h
      simp only [U, A, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, mem_product, mem_inter, mem_sdiff] at h
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := h
      have hxy : x ≠ y := fun e => a6 (e ▸ a3)
      simp only [V, B, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, mem_product, mem_inter, mem_sdiff]
      refine ⟨⟨?_, h2 X a1 a2 x a4 y a5 a3 a6⟩, ⟨a4, ?_⟩, mem_insert_self _ _, a5⟩
      · rw [card_insert_of_notMem (fun h => a6 (mem_of_mem_erase h)), card_erase_of_mem a3]
        have := card_pos.mpr ⟨x, a3⟩; omega
      · rw [mem_insert, mem_erase]; rintro (h | h) <;> [exact hxy h; exact h.1 rfl]
    · rintro ⟨X, x, y⟩ h ⟨X', x', y'⟩ h' e
      simp only [U, A, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, mem_product, mem_inter, mem_sdiff] at h h'
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at e
      obtain ⟨e1, rfl, rfl⟩ := e
      have back : ∀ Z : Finset (Fin n), x ∈ Z → y ∉ Z → insert x ((insert y (Z.erase x)).erase y) = Z := fun Z z1 z2 => by
        rw [erase_insert (fun h => z2 (mem_of_mem_erase h)), insert_erase z1]
      have : X = X' := by rw [← back X h.2.1.1 h.2.2.2, e1, back X' h'.2.1.1 h'.2.2.2]
      subst this; rfl
  have a1 : α * A.card ≤ U.card := by
    rw [cU, mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun X hX => h1 X (mem_filter.mp hX).2.1 (mem_filter.mp hX).2.2
  have a2 : (V.card : ℝ) ≤ β * B.card := by
    rw [cV, mul_comm β, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun X hX => h3 X (mem_filter.mp hX).2.1 (mem_filter.mp hX).2.2
  have a3 : (U.card : ℝ) ≤ V.card := by exact_mod_cast UV
  exact a1.trans (a3.trans a2)

/-- the numbers of labels after an exchange -/
theorem exch_card {X S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X) :
    ((insert y (X.erase x)) ∩ S).card + (if x ∈ S then 1 else 0) = (X ∩ S).card + if y ∈ S then 1 else 0 := by
  classical
  have hxy : y ≠ x := fun e => hy (e ▸ hx)
  have e1 : (insert y (X.erase x)) ∩ S = if y ∈ S then insert y ((X ∩ S).erase x) else (X ∩ S).erase x := by
    ext z; split <;> simp only [mem_inter, mem_insert, mem_erase] <;> constructor <;> intro h <;>
      first | tauto | (rcases h with ⟨rfl | h, h'⟩ <;> tauto)
  have e2 : ((X ∩ S).erase x).card + (if x ∈ S then 1 else 0) = (X ∩ S).card := by
    split
    · next h => exact card_erase_add_one (mem_inter.mpr ⟨hx, h⟩)
    · next h => rw [erase_eq_of_notMem fun h' => h (mem_inter.mp h').2, add_zero]
  rw [e1]
  split
  · rw [card_insert_of_notMem (by simp [hxy, hy])]; omega
  · omega

end Last
