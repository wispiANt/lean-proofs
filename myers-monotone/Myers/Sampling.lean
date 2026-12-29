module

public import Mathlib

@[expose] public section

/-! Six labelled draws. A draw has an extra tag in a finite grid,
used to break ties in both coordinates. We only have to prove the pattern
inequality when all tags differ. The contribution of the other draws costs at
most a constant times N^5, so a sufficiently large single grid suffices. -/

open Finset

namespace Myers.Sampling

abbrev Draw (V : Type*) := Fin 6 → V

theorem sum_tagged {V : Type*} [Fintype V] {N : ℕ} (f : Draw (V × Fin N) → ℤ) :
    ∑ v, f v = ∑ x : Draw V, ∑ t : Draw (Fin N), f (fun i => (x i, t i)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin 6)
    (fun _ => V) (fun _ => Fin N)) _ _ (fun _ => rfl)

theorem sum_untagged {V : Type*} [Fintype V] (N : ℕ) (f : Draw V → ℤ) :
    ∑ v : Draw (V × Fin N), f (Prod.fst ∘ v) = (N : ℤ) ^ 6 * ∑ x, f x := by
  rw [sum_tagged, mul_sum]
  simp [Draw, Function.comp_def]

theorem perm_sum {V : Type*} [Fintype V] (p : Equiv.Perm (Fin 6)) (f : Draw V → ℤ) :
    ∑ v, f (v ∘ p) = ∑ v, f v :=
  Equiv.sum_comp (Equiv.arrowCongr p.symm (Equiv.refl V)) f

open scoped Classical in
theorem bad_tags (N : ℕ) (hN : 5 ≤ N) :
    #{t : Draw (Fin N) | ¬Function.Injective t} ≤ 30 * N ^ 5 := by
  have eq : #{t : Draw (Fin N) | Function.Injective t} = N.descFactorial 6 := by
    rw [← Fintype.card_subtype]
    let e : {t : Draw (Fin N) // Function.Injective t} ≃ (Fin 6 ↪ Fin N) :=
      ⟨fun t => ⟨t.val, t.property⟩, fun t => ⟨t, t.injective⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have total := card_filter_add_card_filter_not (s := (univ : Finset (Draw (Fin N)))) Function.Injective
  rw [eq] at total
  simp only [card_univ, Draw, Fintype.card_fun, Fintype.card_fin] at total
  have h := Nat.pow_sub_le_descFactorial N 6
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 5 + k + 1 - 6 = k by omega] at h
  have bound : (5 + k) ^ 6 ≤ k ^ 6 + 30 * (5 + k) ^ 5 := by
    ring_nf
    omega
  exact Nat.le_of_add_le_add_left (total.le.trans (bound.trans (Nat.add_le_add_right h _)))

theorem grid_lower {V : Type*} [Fintype V] {N : ℕ} (hN : 5 ≤ N) (B : ℕ)
    (f : Draw (V × Fin N) → ℤ) (hb : ∀ v, -(B : ℤ) ≤ f v)
    (hgood : ∀ v, Function.Injective (Prod.snd ∘ v) → 0 ≤ f v) :
    -((Fintype.card V : ℤ) ^ 6 * 30 * B) * (N : ℤ) ^ 5 ≤ ∑ v, f v := by
  classical
  rw [sum_tagged]
  have bound := bad_tags N hN
  calc
    _ = ∑ _ : Draw V, -((30 : ℤ) * N ^ 5 * B) := by simp [Draw]; ring
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      calc
        _ ≤ ∑ t : Draw (Fin N), if ¬Function.Injective t then -(B : ℤ) else 0 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_neg]
          exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity))
        _ ≤ _ := by
          refine sum_le_sum fun t _ => ?_
          split_ifs with ht
          · exact hgood _ ht
          · exact hb _

/-- Exchangeability and tie removal. The residual may be the sum over the four
symmetries. T is integral after clearing denominators. The hypothesis hsum is
where the conditional PSD terms are discarded. -/
theorem six_point {V : Type*} [Fintype V] (T : ℤ) (B : ℕ)
    (f : ∀ N : ℕ, Draw (V × Fin N) → ℤ)
    (hb : ∀ N v, -(B : ℤ) ≤ f N v)
    (hgood : ∀ N v, Function.Injective (Prod.snd ∘ v) →
      0 ≤ ∑ p : Equiv.Perm (Fin 6), f N (v ∘ p))
    (hsum : ∀ N, ∑ v, f N v ≤ (N : ℤ) ^ 6 * T) : 0 ≤ T := by
  let C := Fintype.card V ^ 6 * 30 * B
  let N := C + 5
  have hN : 5 ≤ N := by omega
  let m := Fintype.card (Equiv.Perm (Fin 6))
  have hm : (0 : ℤ) < m := by exact_mod_cast Fintype.card_pos
  have h := grid_lower hN (m * B) (fun v => ∑ p : Equiv.Perm (Fin 6), f N (v ∘ p))
    (fun v => by
      simpa only [m, sum_const, card_univ, nsmul_eq_mul, mul_neg, Nat.cast_mul] using
        sum_le_sum (s := univ) (fun (p : Equiv.Perm (Fin 6)) _ => hb N (v ∘ p))) (hgood N)
  rw [sum_comm] at h
  simp only [perm_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul] at h
  have h' : -(C : ℤ) * (N : ℤ) ^ 5 ≤ ∑ v, f N v := by
    apply le_of_mul_le_mul_left _ hm
    convert h using 1
    dsimp [C]
    ring
  have pos : (0 : ℤ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn : (C : ℤ) < N := by exact_mod_cast (show C < N by omega)
  have k : -(C : ℤ) ≤ N * T := by
    apply le_of_mul_le_mul_right _ (pow_pos pos 5)
    exact (h'.trans (hsum N)).trans_eq (by ring)
  by_contra! hneg
  have := mul_le_mul_of_nonneg_left (show T ≤ -1 by omega) pos.le
  omega

end Myers.Sampling
