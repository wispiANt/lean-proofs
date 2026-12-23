module

public import Bajnok.Kneser
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# Restricted doubling: definitions and basic facts

`rs A` is the set of sums of two distinct elements of `A`.
`cost m d = (2⌈m/d⌉ - 1) d` for `m, d ≥ 1`, and `u n m` is the least cost over divisors of `n`.
`P G` says `u |G| |A| ≤ |rs A| + 2` for every nonempty `A`.
-/

open Finset
open scoped Pointwise

namespace Plagne

variable {G : Type*} [AddCommGroup G]

/-- Sums of two distinct elements of `A`. -/
noncomputable def rs (A : Finset G) : Finset G := by
  classical exact ((A ×ˢ A).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2

lemma mem_rs {A : Finset G} {z : G} : z ∈ rs A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = z := by
  classical
  unfold rs
  simp only [mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, ne⟩, rfl⟩; exact ⟨x, hx, y, hy, ne, rfl⟩
  · rintro ⟨x, hx, y, hy, ne, rfl⟩; exact ⟨x, y, ⟨⟨hx, hy⟩, ne⟩, rfl⟩

variable [DecidableEq G]

lemma rs_nonempty {A : Finset G} (h : 2 ≤ #A) : (rs A).Nonempty := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp h
  exact ⟨x + y, mem_rs.mpr ⟨x, hx, y, hy, ne, rfl⟩⟩

lemma rs_subset_add (A : Finset G) : rs A ⊆ A + A := by
  intro z hz
  obtain ⟨x, hx, y, hy, -, rfl⟩ := mem_rs.mp hz
  exact add_mem_add hx hy

lemma rs_mono {A B : Finset G} (h : A ⊆ B) : rs A ⊆ rs B := by
  intro z hz
  obtain ⟨x, hx, y, hy, ne, rfl⟩ := mem_rs.mp hz
  exact mem_rs.mpr ⟨x, h hx, y, h hy, ne, rfl⟩

lemma rs_image {G' : Type*} [AddCommGroup G'] [DecidableEq G'] (f : G →+ G') (hf : Function.Injective f)
    (A : Finset G) : rs (A.image f) = (rs A).image f := by
  ext z
  simp only [mem_rs, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ne, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, fun h => ne (h ▸ rfl), rfl⟩, map_add f x y⟩
  · rintro ⟨_, ⟨x, hx, y, hy, ne, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun h => ne (hf h), (map_add f x y).symm⟩

lemma rs_translate (A : Finset G) (t : G) :
    rs (A.image (· + t)) = (rs A).image (· + (t + t)) := by
  ext z
  simp only [mem_rs, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ne, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, fun h => ne (h ▸ rfl), rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, ne, rfl⟩, rfl⟩
    exact ⟨x + t, ⟨x, hx, rfl⟩, y + t, ⟨y, hy, rfl⟩, fun h => ne (add_right_cancel h),
      by abel⟩

lemma card_rs_translate (A : Finset G) (t : G) :
    #(rs (A.image (· + t))) = #(rs A) := by
  rw [rs_translate, card_image_of_injective _ (add_left_injective _)]

lemma add_image_translate (A : Finset G) (t : G) :
    A.image (· + t) + A.image (· + t) = (A + A).image (· + (t + t)) := by
  ext z
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x + t, ⟨x, hx, rfl⟩, y + t, ⟨y, hy, rfl⟩, by abel⟩

/-- `(2⌈m/d⌉ - 1) d` for positive `m` and `d`. -/
def cost (m d : ℕ) : ℕ := (2 * ((m - 1) / d) + 1) * d

/-- The least cost over the positive divisors of `n`. -/
noncomputable def u (n m : ℕ) : ℕ := sInf ((fun d => cost m d) '' {d | 0 < d ∧ d ∣ n})

lemma u_le {n m d : ℕ} (hd : 0 < d) (hdn : d ∣ n) : u n m ≤ cost m d :=
  Nat.sInf_le ⟨d, ⟨hd, hdn⟩, rfl⟩

lemma u_spec {n : ℕ} (hn : 0 < n) (m : ℕ) : ∃ d, 0 < d ∧ d ∣ n ∧ u n m = cost m d := by
  have ne : ((fun d => cost m d) '' {d | 0 < d ∧ d ∣ n}).Nonempty :=
    ⟨_, 1, ⟨one_pos, one_dvd n⟩, rfl⟩
  obtain ⟨d, ⟨hd, hdn⟩, e⟩ := Nat.sInf_mem ne
  exact ⟨d, hd, hdn, e.symm⟩

lemma le_u {n m c : ℕ} (hn : 0 < n) (h : ∀ d, 0 < d → d ∣ n → c ≤ cost m d) : c ≤ u n m := by
  obtain ⟨d, hd, hdn, e⟩ := u_spec hn m
  rw [e]; exact h d hd hdn

/-! ### Ceiling arithmetic -/

lemma ceil_mul_ge (m d : ℕ) (hd : 0 < d) : m ≤ ((m - 1) / d + 1) * d := by
  have := Nat.lt_div_mul_add (a := m - 1) hd
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [add_mul, one_mul]; omega

lemma ceil_mul_lt (m d : ℕ) (hm : 0 < m) : (m - 1) / d * d < m := by
  have := Nat.div_mul_le_self (m - 1) d
  omega

/-- If `m ≤ c d` with `c ≥ 1` then `cost m d ≤ (2c - 1) d`. -/
lemma cost_le {m d c : ℕ} (hd : 0 < d) (hc : 1 ≤ c) (h : m ≤ c * d) :
    cost m d ≤ (2 * c - 1) * d := by
  unfold cost
  have : (m - 1) / d < c := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have := Nat.mul_pos (by omega : 0 < c) hd
    omega
  apply Nat.mul_le_mul_right; omega

/-- If `(c - 1) d < m` then `(2c - 1) d ≤ cost m d`. -/
lemma le_cost {m d c : ℕ} (hd : 0 < d) (h : (c - 1) * d < m) :
    (2 * c - 1) * d ≤ cost m d := by
  unfold cost
  have : c - 1 ≤ (m - 1) / d := by
    rw [Nat.le_div_iff_mul_le hd]; omega
  apply Nat.mul_le_mul_right; omega

lemma cost_ge (m d : ℕ) (hd : 0 < d) : m ≤ cost m d := by
  have := ceil_mul_ge m d hd
  unfold cost
  exact this.trans (Nat.mul_le_mul_right _ (by omega))

lemma cost_mono {m m' : ℕ} (d : ℕ) (h : m ≤ m') : cost m d ≤ cost m' d := by
  unfold cost
  apply Nat.mul_le_mul_right
  have := Nat.div_le_div_right (c := d) (Nat.sub_le_sub_right h 1)
  omega

lemma u_mono (n : ℕ) {m m' : ℕ} (hn : 0 < n) (h : m ≤ m') : u n m ≤ u n m' := by
  obtain ⟨d, hd, hdn, e⟩ := u_spec hn m'
  rw [e]; exact (u_le hd hdn).trans (cost_mono d h)

lemma u_ge {n m : ℕ} (hn : 0 < n) : m ≤ u n m := by
  obtain ⟨d, hd, _, e⟩ := u_spec hn m
  rw [e]; exact cost_ge m d hd

lemma u_le_two_mul (n : ℕ) {m : ℕ} (hm : 1 ≤ m) : u n m ≤ 2 * m - 1 := by
  have := u_le (n := n) (m := m) one_pos (one_dvd n)
  unfold cost at this
  simp at this; omega

lemma u_one (n : ℕ) : u n 1 ≤ 1 := by
  have := u_le_two_mul n (le_refl 1); omega

lemma u_dvd {n n' m : ℕ} (hn : 0 < n) (h : n ∣ n') : u n' m ≤ u n m := by
  obtain ⟨d, hd, hdn, e⟩ := u_spec hn m
  rw [e]; exact u_le hd (hdn.trans h)

lemma u_le_self {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (h : m ≤ n) : u n m ≤ n := by
  have := u_le (n := n) (m := m) hn dvd_rfl
  have h2 := cost_le (m := m) (d := n) (c := 1) hn le_rfl (by omega)
  omega

/-- Scaling by a subgroup of order k: u(kn', ak) ≤ k u(n', a). -/
lemma u_mul {k n' a : ℕ} (hk : 0 < k) (hn' : 0 < n') (ha : 1 ≤ a) :
    u (k * n') (a * k) ≤ k * u n' a := by
  obtain ⟨d, hd, hdn, e⟩ := u_spec hn' a
  rw [e]
  have h := u_le (n := k * n') (m := a * k) (d := d * k) (Nat.mul_pos hd hk)
    (by rw [mul_comm k]; exact Nat.mul_dvd_mul_right hdn k)
  refine h.trans (le_of_eq ?_)
  unfold cost
  have : (a * k - 1) / (d * k) = (a - 1) / d := by
    rw [mul_comm d k, ← Nat.div_div_eq_div_mul]
    congr 1
    apply Nat.div_eq_of_lt_le
    · rcases Nat.eq_zero_or_pos k with rfl | _
      · omega
      · have : (a - 1) * k + k = a * k := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
        omega
    · have : (a - 1 + 1) * k = a * k := by rw [Nat.sub_add_cancel ha]
      have : 0 < a * k := Nat.mul_pos ha hk
      omega
  rw [this]; ring

end Plagne
