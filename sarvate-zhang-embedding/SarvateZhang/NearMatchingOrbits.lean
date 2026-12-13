module

public import SarvateZhang.NearMatchingParameters
public import SarvateZhang.RoundRobin
public import SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem natCast_injective_below {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- The reflected pairs have an odd absolute difference, and even the
complement of that difference lies outside the retired half-lengths. -/
theorem oddDifference_avoids_doubledHalfLength {n k m a d : ℕ}
    (hk : k + 2 * m ≤ n) (ha : a < k) (hao : a % 2 = 1) (hd : d ≤ m) :
    (a : ZMod n) ≠ (d : ZMod n) + d ∧ (a : ZMod n) ≠ -((d : ZMod n) + d) := by
  constructor
  · intro he
    have hz : (a : ZMod n) = ((2 * d : ℕ) : ZMod n) := by
      simpa [Nat.cast_mul, two_mul] using he
    have h := natCast_injective_below (by omega) (by omega) hz
    omega
  · intro he
    have hz : ((a + 2 * d : ℕ) : ZMod n) = 0 := by
      push_cast
      linear_combination he
    exact zmod_natCast_ne_zero (by omega) (by omega) hz

/-- A sum of endpoints determines the translation, even when the base
matching has all three possible endpoint sums 0, k, and -k. -/
theorem nearMatching_translation_unique {n h k : ℕ} (hn : n % 2 = 1)
    (hk : k % 2 = 1) (hh : h ≤ k) (hkn : 2 * h + k ≤ n)
    {i j : Fin h} {a b : ZMod n}
    (ha : a = 0 ∨ a = (k : ZMod n) ∨ a = -(k : ZMod n))
    (hb : b = 0 ∨ b = (k : ZMod n) ∨ b = -(k : ZMod n))
    (he : a + (i.val : ZMod n) + i.val = b + (j.val : ZMod n) + j.val) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hzero (i j : Fin h)
      (he : (i.val : ZMod n) + i.val = (k : ZMod n) + j.val + j.val) : False := by
    have hi := i.isLt
    have hj := j.isLt
    have hv : ((2 * i.val : ℕ) : ZMod n) = ((k + 2 * j.val : ℕ) : ZMod n) := by
      push_cast
      linear_combination he
    have hv := natCast_injective_below (by omega) (by omega) hv
    omega
  have hplus (i j : Fin h)
      (he : (k : ZMod n) + i.val + i.val = -(k : ZMod n) + j.val + j.val) : False := by
    have hi := i.isLt
    have hj := j.isLt
    have hv : ((i.val : ZMod n) + k) + ((i.val : ZMod n) + k) = (j.val : ZMod n) + j.val := by
      linear_combination he
    have hd := (zmod_double_bijective (n := n) (by rwa [Nat.odd_iff])).1 hv
    have hz : ((i.val + k : ℕ) : ZMod n) = (j.val : ZMod n) := by simpa using hd
    have hv := natCast_injective_below (by omega) (by omega) hz
    omega
  have hs (d : ZMod n)
      (he : d + (i.val : ZMod n) + i.val = d + (j.val : ZMod n) + j.val) : i = j := by
    have hh : (i.val : ZMod n) + i.val = (j.val : ZMod n) + j.val := by linear_combination he
    have hd := (zmod_double_bijective (n := n) (by rwa [Nat.odd_iff])).1 hh
    exact Fin.ext (natCast_injective_below (by omega) (by omega) hd)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact hs _ he
  · exact (hzero i j (by linear_combination he)).elim
  · exact (hzero j i (by linear_combination -he)).elim
  · exact (hzero j i (by linear_combination -he)).elim
  · exact hs _ he
  · exact (hplus i j he).elim
  · exact (hzero i j (by linear_combination he)).elim
  · exact (hplus j i he.symm).elim
  · exact hs _ he

/-- Translate a base near-perfect matching at the first h midpoints.
The three possible pair sums prove edge disjointness of the translates. -/
theorem exists_nearMatchings_from_base {n h k : ℕ} (hn : n % 2 = 1)
    (hk : k % 2 = 1) (hh : h ≤ k) (hkn : 2 * h + k ≤ n)
    (base : ZMod n → ZMod n) (hbase : Function.Involutive base)
    (hfix : ∀ x, base x = x ↔ x = 0)
    (hcenter : ∀ x, base x + x = 0 ∨ base x + x = (k : ZMod n) ∨ base x + x = -(k : ZMod n))
    (S : Finset ℕ)
    (havoid : ∀ {x d}, x ≠ 0 → d ∈ S →
      base x - x ≠ (d : ZMod n) + d ∧ base x - x ≠ -((d : ZMod n) + d)) :
    ∃ F : Fin h → Equiv.Perm (ZMod n),
      (∀ i, Function.Involutive (F i)) ∧
      (∀ i x, F i x = x ↔ x = (i.val : ZMod n)) ∧
      (∀ i j x, F i x = F j x → i = j) ∧
      (∀ i x d, F i x ≠ x → d ∈ S →
        F i x - x ≠ (d : ZMod n) + d ∧ F i x - x ≠ -((d : ZMod n) + d)) := by
  let A (i : Fin h) (x : ZMod n) := base (x - i.val) + i.val
  have hA (i : Fin h) : Function.Involutive (A i) := by
    intro x
    simp [A, hbase (x - i.val)]
  let F (i : Fin h) : Equiv.Perm (ZMod n) := Function.Involutive.toPerm (A i) (hA i)
  have hFfix (i : Fin h) (x : ZMod n) : F i x = x ↔ x = (i.val : ZMod n) := by
    change base (x - i.val) + i.val = x ↔ _
    rw [← eq_sub_iff_add_eq, hfix, sub_eq_zero]
  refine ⟨F, hA, hFfix, ?_, ?_⟩
  · intro i j x he
    apply nearMatching_translation_unique hn hk hh hkn (hcenter (x - i.val)) (hcenter (x - j.val))
    change base (x - i.val) + i.val = base (x - j.val) + j.val at he
    linear_combination he
  · intro i x d hne hd
    have h := havoid (x := x - i.val) (d := d) (by
      intro he
      exact hne ((hFfix i x).mpr (sub_eq_zero.mp he))) hd
    change base (x - i.val) + i.val - x ≠ (d : ZMod n) + d ∧
      base (x - i.val) + i.val - x ≠ -((d : ZMod n) + d)
    have he : base (x - i.val) + i.val - x = base (x - i.val) - (x - i.val) := by abel
    simpa only [he] using h

#print axioms exists_nearMatchings_from_base

end SarvateZhang
