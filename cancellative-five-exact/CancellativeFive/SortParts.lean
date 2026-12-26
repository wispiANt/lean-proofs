module

public import CancellativeFive.Eventual

@[expose] public section

/-! Equality in the integer five-part product bound, including a permutation. -/

namespace CancellativeFive

open Finset

private theorem no_gap_parts {n : ℕ} (a : Fin 5 → ℕ) (ha : ∀ i, 0 < a i)
    (hs : ∑ i, a i = n) (he : P n ≤ ∏ i, a i) (i j : Fin 5) :
    a i ≤ a j + 1 := by
  by_contra gap
  have hij : i ≠ j := by intro h; rw [h] at gap; omega
  let b := fun k => if k = i then a i - 1 else if k = j then a j + 1 else a k
  let R := (univ.erase i).erase j
  have hi : i ∈ (univ : Finset (Fin 5)) := mem_univ i
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hr (k) (hk : k ∈ R) : b k = a k := by
    simp [b, ne_of_mem_erase hk, ne_of_mem_erase (mem_of_mem_erase hk)]
  have bi : b i = a i - 1 := by simp [b]
  have bj : b j = a j + 1 := by simp [b, hij.symm]
  have hb : ∑ k, b k = n := by
    rw [← hs, ← add_sum_erase _ b hi, ← add_sum_erase _ a hi, ← add_sum_erase _ b hj,
      ← add_sum_erase _ a hj, sum_congr (s₂ := R) rfl hr, bi, bj]
    rw [← add_assoc, ← add_assoc (a i) (a j)]
    congr 1
    omega
  have hle := prod5_le univ (by simp : (univ : Finset (Fin 5)).card = 5) _ b rfl
  rw [hb] at hle
  apply (not_lt_of_ge (hle.trans he))
  rw [← mul_prod_erase _ b hi, ← mul_prod_erase _ a hi, ← mul_prod_erase _ b hj,
    ← mul_prod_erase _ a hj, prod_congr (s₂ := R) rfl hr, bi, bj, ← mul_assoc, ← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (prod_pos fun i _ => ha i)
  obtain ⟨x, hx⟩ : ∃ x, a i = x + 1 := ⟨a i - 1, by omega⟩
  rw [hx, Nat.add_sub_cancel]
  have : a j < x := by omega
  nlinarith

private theorem count_large_parts {n : ℕ} (a : Fin 5 → ℕ) (hs : ∑ i, a i = n)
    (hr : ∀ i, n / 5 ≤ a i ∧ a i ≤ n / 5 + 1) :
    Fintype.card {i // a i = n / 5 + 1} = n - 5 * (n / 5) := by
  have hh (i : Fin 5) (_ : i ∈ (univ : Finset (Fin 5))) :
      a i = n / 5 + (if a i = n / 5 + 1 then 1 else 0) := by
    have := hr i
    split <;> omega
  rw [sum_congr rfl hh, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin, ← card_filter] at hs
  rw [Fintype.card_subtype]
  omega

theorem sort_parts {n : ℕ} (a : Fin 5 → ℕ) (ha : ∀ i, 0 < a i) (hs : ∑ i, a i = n)
    (he : P n ≤ ∏ i, a i) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, a (σ i) = (n + i.val) / 5 := by
  have hr (i : Fin 5) : n / 5 ≤ a i ∧ a i ≤ n / 5 + 1 := by
    have hgap := no_gap_parts a ha hs he
    have up := sum_le_sum (s := univ.erase i) (fun j _ => hgap j i)
    have lo := sum_le_sum (s := univ.erase i) (fun j _ => hgap i j)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin] at lo up
    rw [← add_sum_erase _ a (mem_univ i)] at hs
    omega
  let b : Fin 5 → ℕ := fun i => (n + i.val) / 5
  have br (i : Fin 5) : n / 5 ≤ b i ∧ b i ≤ n / 5 + 1 := by unfold b; omega
  have bs : ∑ i, b i = n := by
    rw [Fin.sum_univ_five]
    change (n + 0) / 5 + (n + 1) / 5 + (n + 2) / 5 + (n + 3) / 5 + (n + 4) / 5 = n
    omega
  let p := fun i => b i = n / 5 + 1
  let q := fun i => a i = n / 5 + 1
  have h : Fintype.card {i // p i} = Fintype.card {i // q i} :=
    (count_large_parts b bs br).trans (count_large_parts a hs hr).symm
  let e := Fintype.equivOfCardEq h
  let f : {i // ¬ p i} ≃ {i // ¬ q i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h])
  let σ := (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl q))
  refine ⟨σ, ?_⟩
  intro i
  change a (σ i) = b i
  obtain ⟨x, rfl⟩ := (Equiv.sumCompl p).surjective i
  unfold σ
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
  cases x with
  | inl x => exact (show a (e x).val = n / 5 + 1 from (e x).property).trans x.property.symm
  | inr x =>
    change a (f x).val = b x.val
    have ax : a (f x).val ≠ n / 5 + 1 := (f x).property
    have bx : b x.val ≠ n / 5 + 1 := x.property
    have := hr (f x).val
    have := br x.val
    omega

end CancellativeFive
