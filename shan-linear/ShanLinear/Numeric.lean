module

public import ShanLinear.Assignment

@[expose] public section
namespace ShanLinear
open Finset

/-- Integer exponential majorant, tightest at 17 and 18. -/
theorem majorant (k : ℕ) : 2 * k * 17^k ≤ 13 * 18^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 17
    · exact (by decide +kernel : ∀ n : Fin 17,
        2 * (n.val+1) * 17^(n.val+1) ≤ 13 * 18^(n.val+1)) ⟨k,h⟩
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (2 * (k+1) * 17) * 17^k := by ac_rfl
      _ ≤ (2 * k * 18) * 17^k := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * k * 17^k) * 18 := by ac_rfl
      _ ≤ _ := by rw [← Nat.mul_assoc 13]; exact Nat.mul_le_mul_right _ ih

private theorem ratio {p k m u : ℕ} (h : 2^u * p * 17^k ≤ 13^u * 18^k)
    (le : k ≤ m) : 2^u * p * 17^m ≤ 13^u * 18^m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add, Nat.pow_add 18, ← Nat.mul_assoc, ← Nat.mul_assoc (13^u)]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

private theorem combine {a b c d e f g h i j k : ℕ}
    (x : a * b * c ≤ d * e) (y : f * g ≤ h * i)
    (z : d * h * e * j ≤ a * f * c * k) (pos : 0 < a * f * c) :
    b * g * j ≤ k * i := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (a * b * c) * (f * g) * j := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right j (Nat.mul_le_mul x y)
    _ = (d * h * e * j) * i := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ z
    _ = _ := by ac_rfl

private theorem budget {p u b s t : ℕ} (ht : 3882 ≤ t) (h : 2^u * p * 17^(307*s) ≤ 13^u * 18^(307*s))
    (hub : u+b = 18*s) (hb : b ≤ 647) :
    p * 307^b * 2^(21*s) ≤ (Nat.choose 307 18)^s * 2^t := by
  have fixed : 13^18 * 18^307 * 2^21 ≤ 2^18 * 17^307 * Nat.choose 307 18 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have hs := Nat.pow_le_pow_left fixed s
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hs
  have extra : (2 * 307)^b ≤ 13^b * 2^t := by
    apply (Nat.pow_le_pow_left (by decide : 2 * 307 ≤ 13 * 2^6) b).trans
    rw [Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mul_pow] at extra
  rw [← hub, Nat.pow_add 13, Nat.pow_add 2 u b] at hs
  exact combine h extra hs (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))

theorem tuple_bound {P I : Type} [DecidableEq P] [DecidableEq I] [Fintype I]
    (H : I → Finset P) (U : Finset P) (E : Finset (I → Finset P))
    (hk : ∀ i, (H i).card = 307)
    (valid : ∀ g ∈ E, ∀ i, g i ⊆ H i ∧ (g i).card = 18)
    (covers : ∀ g ∈ E, ∀ x ∈ U, ∃ i, x ∈ g i)
    (lo : 18 * Fintype.card I ≤ U.card + 647) :
    E.card * 2^(21 * Fintype.card I) ≤
      (Nat.choose 307 18)^(Fintype.card I) * 2^3882 := by
  by_cases ne : E.Nonempty
  · obtain ⟨g,hg⟩ := ne
    have hi : U.card ≤ Fintype.card I * 18 := by
      have sub : U ⊆ univ.biUnion g := by
        intro x hx
        obtain ⟨i,hi⟩ := covers g hg x hx
        exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
      apply (card_le_card sub).trans
      apply card_biUnion_le.trans
      simp only [fun i => (valid g hg i).2, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
      exact le_rfl
    let f := fun x : U => (univ.filter fun i => x.val ∈ H i).card
    have sm : ∑ x, f x ≤ 307 * Fintype.card I := by
      simp only [f, card_filter]
      rw [sum_comm]
      have key (i : I) : (∑ x : U, if x.val ∈ H i then 1 else 0) ≤ 307 := by
        rw [← card_filter, ← hk i]
        exact card_le_card_of_injOn Subtype.val (fun x hx => (mem_filter.mp hx).2)
          Subtype.val_injective.injOn
      apply (sum_le_card_nsmul univ _ _ (fun i _ => key i)).trans
      simp [Nat.mul_comm]
    have prod := prod_le_prod (s := univ) (fun x _ => majorant (f x))
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe,
      prod_pow_eq_pow_sum] at prod
    apply (Nat.mul_le_mul_right _ (assignment_count H U E hk valid covers)).trans
    exact budget le_rfl (ratio prod sm) (by omega) (by omega)
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.zero_mul]
    exact Nat.zero_le _

end ShanLinear
