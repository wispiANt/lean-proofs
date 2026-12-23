module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section


/-! # The loss accounting (informal-proof.md, section 5), as pure arithmetic

`Abar` are the cosets met by `A`, `a x` the fibre sizes, `r x` the sizes of the restricted
sums inside a fibre, `w x = u(k, a x)`, `U2 = u(2N, m)`.
-/

open Finset

namespace Plagne

variable {ι : Type*} [DecidableEq ι]

lemma pair_le {s : Finset ι} {f : ι → ℕ} {x y : ι} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    f x + f y ≤ ∑ z ∈ s, f z := by
  rw [← sum_pair hxy]
  exact sum_le_sum_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)

lemma accounting (Abar Xd : Finset ι) (hXd : Xd ⊆ Abar) (a r w : ι → ℕ) (k q m j t U2 : ℕ)
    (hk : 0 < k) (hq : #Abar = q) (ha : ∀ x ∈ Abar, a x ≤ k) (hm : ∑ x ∈ Abar, a x = m)
    (he : (q - 1) * k < m) (hXdj : #Xd ≤ j + 2) (hr : ∀ x ∈ Xd, r x ≤ k)
    (hU2 : U2 ≤ (2 * q - 1) * k) (hσa : ∀ x ∈ Abar, U2 ≤ 2 * (q - 1) * k + w x)
    (hσb : U2 ≤ 2 * m - 1) (hwa : ∀ x ∈ Abar, a x ≤ w x)
    (hcase : (∀ x ∈ Xd, w x ≤ r x + 1 ∧ (k < 2 * a x → k ≤ r x + 1)) ∨
      (1 ≤ t ∧ 3 * t ≤ k ∧ (2 ∣ k → 2 ≤ t) ∧ ∀ x ∈ Xd, w x ≤ r x + 2 ∧
        (k < 2 * a x → k ≤ r x + 2) ∧ (r x < k → k ≤ t + 2 * (k - a x)))) :
    ∑ x ∈ Xd, (k - r x) + U2 ≤ k * j + 2 + (2 * q - 1) * k := by
  -- total deficiency
  set E := ∑ x ∈ Abar, (k - a x) with hEdef
  have hE : E + m = q * k := by
    have : ∑ x ∈ Abar, ((k - a x) + a x) = #Abar * k :=
      sum_const_nat (fun x hx => tsub_add_cancel_of_le (ha x hx))
    rw [sum_add_distrib] at this
    rw [hEdef, ← hm, this, hq]
  have qpos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; rw [card_eq_zero] at hq; subst hq; simp at hm; omega
    · exact h
  have hEk : E < k := by
    have : (q - 1) * k + k = q * k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel qpos]
    omega
  have e2 : (2 * q - 1) * k = 2 * ((q - 1) * k) + k := by
    have : 2 * q - 1 = 2 * (q - 1) + 1 := by omega
    rw [this]; ring
  have e3 : q * k = (q - 1) * k + k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel qpos]
  -- σa in the form k - w ≤ σ
  have sa : ∀ x ∈ Abar, k + U2 ≤ w x + (2 * q - 1) * k := by
    intro x hx
    have := hσa x hx
    rw [mul_assoc] at this
    omega
  -- At most one occupied fibre has size at most k/2.
  have onebig : ∀ x ∈ Abar, ∀ y ∈ Abar, x ≠ y → 2 * a x ≤ k → 2 * a y ≤ k → False := by
    intro x hx y hy hxy bx by'
    have := pair_le (f := fun z => k - a z) hx hy hxy
    have := ha x hx; have := ha y hy
    omega
  rcases hcase with h2 | ⟨t1, t3, teven, hn⟩
  · -- K is a 2-group
    have each : ∀ x ∈ Xd, (k - r x) + U2 ≤ 1 + (2 * q - 1) * k := by
      intro x hx
      have := (h2 x hx).1
      have := sa x (hXd hx)
      omega
    have jk : j ≤ k * j := Nat.le_mul_of_pos_left _ hk
    by_cases hb : ∃ b ∈ Xd, 2 * a b ≤ k
    · obtain ⟨b, hb, bb⟩ := hb
      rw [← add_sum_erase _ _ hb]
      have : ∑ x ∈ Xd.erase b, (k - r x) ≤ #(Xd.erase b) := by
        rw [card_eq_sum_ones]
        apply sum_le_sum
        intro x hx
        have hxb := ne_of_mem_erase hx
        have hx' := mem_of_mem_erase hx
        have nb : ¬ 2 * a x ≤ k := fun h => onebig x (hXd hx') b (hXd hb) hxb h bb
        have := (h2 x hx').2 (by omega)
        omega
      have := card_erase_of_mem hb
      have := each b hb
      have : 1 ≤ #Xd := card_pos.mpr ⟨b, hb⟩
      omega
    · push_neg at hb
      have : ∑ x ∈ Xd, (k - r x) ≤ #Xd := by
        rw [card_eq_sum_ones]
        apply sum_le_sum
        intro x hx
        have := (h2 x hx).2 (hb x hx)
        omega
      omega
  · -- K is not a 2-group
    rw [← sum_filter_of_ne (p := fun x => r x < k) (by intro x _ h; omega)]
    obtain ⟨R, hRdef⟩ : ∃ R, R = Xd.filter (fun x => r x < k) := ⟨_, rfl⟩
    rw [← hRdef]
    have memR : ∀ x ∈ R, x ∈ Xd ∧ r x < k := by
      intro x hx; rw [hRdef] at hx; exact mem_filter.mp hx
    have deep : ∀ x ∈ R, k ≤ t + 2 * (k - a x) := fun x hx =>
      (hn x (memR x hx).1).2.2 (memR x hx).2
    have sub : ∀ x ∈ R, x ∈ Abar := fun x hx => hXd (memR x hx).1
    have subX : ∀ x ∈ R, x ∈ Xd := fun x hx => (memR x hx).1
    have sumR : ∑ x ∈ R, (k - a x) ≤ E := sum_le_sum_of_subset (fun x hx => sub x hx)
    -- at most two cosets carry a loss
    have hR : #R ≤ 2 := by
      by_contra hR3
      have : #R • (k - t) ≤ ∑ x ∈ R, 2 * (k - a x) :=
        card_nsmul_le_sum _ _ _ (fun x hx => by have := deep x hx; omega)
      rw [← mul_sum, nsmul_eq_mul, Nat.cast_id] at this
      have : 3 * (k - t) ≤ #R * (k - t) := Nat.mul_le_mul_right _ (by omega)
      omega
    have σ0 : U2 ≤ (2 * q - 1) * k := hU2
    interval_cases hc : #R
    · rw [card_eq_zero.mp hc]; simp; omega
    · obtain ⟨x, hx⟩ := card_eq_one.mp hc
      rw [hx, sum_singleton]
      have hxR : x ∈ R := by rw [hx]; exact mem_singleton_self x
      obtain ⟨hw, hnb, -⟩ := hn x (subX x hxR)
      have := sa x (sub x hxR)
      have : 0 ≤ k * j := Nat.zero_le _
      by_cases bx : 2 * a x ≤ k
      · omega
      · have := hnb (by omega); omega
    · obtain ⟨x, y, hxy, hxyR⟩ := card_eq_two.mp hc
      have hxR : x ∈ R := by rw [hxyR]; simp
      have hyR : y ∈ R := by rw [hxyR]; simp
      rw [hxyR, sum_pair hxy]
      obtain ⟨hwx, hnbx, -⟩ := hn x (subX x hxR)
      obtain ⟨hwy, hnby, -⟩ := hn y (subX y hyR)
      have dx := deep x hxR
      have dy := deep y hyR
      have pe := pair_le (f := fun z => k - a z) (sub x hxR) (sub y hyR) hxy
      have ax := ha x (sub x hxR)
      have ay := ha y (sub y hyR)
      have wx := hwa x (sub x hxR)
      have wy := hwa y (sub y hyR)
      have sx := sa x (sub x hxR)
      have sy := sa y (sub y hyR)
      have : 0 ≤ k * j := Nat.zero_le _
      have kt : 2 ∣ k ∨ ¬ 2 ∣ k := em _
      by_cases bx : 2 * a x ≤ k <;> by_cases by' : 2 * a y ≤ k
      · exact (onebig x (sub x hxR) y (sub y hyR) hxy bx by').elim
      · have := hnby (by omega)
        rcases kt with kt | kt
        · have := teven kt; omega
        · omega
      · have := hnbx (by omega)
        rcases kt with kt | kt
        · have := teven kt; omega
        · omega
      · have := hnbx (by omega); have := hnby (by omega)
        omega

end Plagne
