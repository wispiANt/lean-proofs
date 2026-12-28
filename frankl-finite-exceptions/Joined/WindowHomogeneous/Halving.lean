module

public import Joined.WindowMerge.UnevenTree

@[expose] public section

/-! The tree of 18.7. The `r` rows are halved repeatedly, with halves that differ by at most
one row. After `h` steps the groups have `q` or `q+1` rows, `q = ⌊r/2^h⌋`. The test at a node
depends only on its size, so the induction runs over the sizes. -/

namespace WindowHomogeneous

open WindowMerge

def upHalf (m : ℕ) : ℕ := (m+1)/2
def loHalf (m : ℕ) : ℕ := m/2

theorem halves_add (m : ℕ) : upHalf m+loHalf m = m := by unfold upHalf loHalf; omega

theorem halves_near (m : ℕ) : loHalf m ≤ upHalf m ∧ upHalf m ≤ loHalf m+1 := by
  unfold upHalf loHalf; omega

/-- The sizes above first groups of `q` or `q+1` rows, `2^j q ≤ m ≤ 2^j(q+1)`. -/
def Level (q j m : ℕ) : Prop := 2^j*q ≤ m ∧ m ≤ 2^j*(q+1)

/-- The sizes of the nodes. -/
def Admissible (q m : ℕ) : Prop := (0 < m ∧ m < q) ∨ ∃ j, Level q j m

theorem Level.halves {q j m : ℕ} (h : Level q (j+1) m) :
    Level q j (upHalf m) ∧ Level q j (loHalf m) := by
  unfold Level at *
  rw [pow_succ] at h
  have h₁ : 2^j*2*q = 2*(2^j*q) := by ring
  have h₂ : 2^j*2*(q+1) = 2*(2^j*(q+1)) := by ring
  rw [h₁,h₂] at h
  unfold upHalf loHalf; omega

theorem level_zero {q m : ℕ} : Level q 0 m ↔ m = q ∨ m = q+1 := by
  unfold Level; omega

theorem Level.le {q j m : ℕ} (h : Level q j m) : q ≤ m :=
  (Nat.le_mul_of_pos_left q (by positivity)).trans h.1

theorem level_top (r h : ℕ) : Level (r/2^h) h r := by
  have h₁ := Nat.div_add_mod r (2^h)
  have h₂ := Nat.mod_lt r (show 0 < 2^h by positivity)
  unfold Level
  constructor
  · omega
  · rw [mul_add,mul_one]; omega

/-- The halves of a first group are below `q`. -/
theorem first_halves {q m : ℕ} (hq : 3 ≤ q) (h : m = q ∨ m = q+1) :
    (0 < upHalf m ∧ upHalf m < q) ∧ 0 < loHalf m ∧ loHalf m < q := by
  unfold upHalf loHalf; omega

theorem Admissible.halves {q m : ℕ} (hq : 3 ≤ q) (h : Admissible q m) (hm : 2 ≤ m) :
    Admissible q (upHalf m) ∧ Admissible q (loHalf m) := by
  rcases h with h | ⟨j,h⟩
  · exact ⟨Or.inl (by unfold upHalf; omega),Or.inl (by unfold loHalf; omega)⟩
  · cases j with
    | zero => exact ⟨Or.inl (first_halves hq (level_zero.mp h)).1,
        Or.inl (first_halves hq (level_zero.mp h)).2⟩
    | succ j => exact ⟨Or.inr ⟨j,h.halves.1⟩,Or.inr ⟨j,h.halves.2⟩⟩

/-- Induction over the sizes. -/
theorem halving_induction {q : ℕ} (hq : 3 ≤ q) {P : ℕ → Prop} (h₁ : P 1)
    (h₂ : ∀ m, 2 ≤ m → Admissible q m → Admissible q (upHalf m) → Admissible q (loHalf m) →
      P (upHalf m) → P (loHalf m) → P m) (m : ℕ) (hm : Admissible q m) : P m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm₀ : 0 < m := by
      rcases hm with h | ⟨j,h⟩
      · exact h.1
      · have := h.le; omega
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      exact h₁
    · obtain ⟨ha,hb⟩ := hm.halves hq h
      exact h₂ m h hm ha hb (ih _ (by unfold upHalf; omega) ha) (ih _ (by unfold loHalf; omega) hb)

/-- The part of the tree above size `A`, with leaves of size between `A` and `2A`. -/
theorem halving_tree {A : ℕ} (hA : 1 ≤ A) {q : ℕ} (hq : 3 ≤ q) (hqA : q+1 < 2*A) (n : ℕ)
    (hn : A ≤ n) (hadm : Admissible q n) :
    ∃ t : MergeShape, t.rows = n ∧ t.IsBalanced A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n (2*A) with h | h
    · refine ⟨.leaf (n-1),?_,?_⟩
      · change n-1+1 = n; omega
      · change A ≤ n-1+1; omega
    · obtain ⟨ha,hb⟩ := hadm.halves hq (by omega)
      obtain ⟨x,hx,hx'⟩ := ih (upHalf n) (by unfold upHalf; omega) (by unfold upHalf; omega) ha
      obtain ⟨y,hy,hy'⟩ := ih (loHalf n) (by unfold loHalf; omega) (by unfold loHalf; omega) hb
      refine ⟨.split x y,?_,?_⟩
      · change x.rows+y.rows = n; rw [hx,hy,halves_add]
      · change x.rows ≤ y.rows+1 ∧ y.rows ≤ x.rows+1 ∧ _ ∧ _
        rw [hx,hy]
        have := halves_near n
        exact ⟨this.2,by omega,hx',hy'⟩

/-- For every `r ≥ q₀` there is a depth with first groups of size between `q₀` and `2q₀`. -/
theorem exists_depth {q₀ r : ℕ} (hq : 0 < q₀) (hr : q₀ ≤ r) :
    ∃ h, q₀ ≤ r/2^h ∧ r/2^h < 2*q₀ := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r (2*q₀) with h | h
    · exact ⟨0,by simpa using hr,by simpa using h⟩
    · obtain ⟨k,h₁,h₂⟩ := ih (r/2) (by omega) (by omega)
      exact ⟨k+1,by rwa [pow_succ',← Nat.div_div_eq_div_mul],
        by rwa [pow_succ',← Nat.div_div_eq_div_mul]⟩

end WindowHomogeneous
