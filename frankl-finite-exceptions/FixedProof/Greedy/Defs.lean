module

public import FixedProof.Last.Cutoff

@[expose] public section

/-! §10: tests, designations, rows. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

/-- A test (§10) at the width `m`: acceptance `acc l X` of the `d`-sets `X` of offset `l`, for `-B < l ≤ L`. Condition (i): replacing
an inside label by an outside label keeps acceptance, one offset lower. Offsets `≤ -B` count as accepted, offsets `> L` as
rejected. Condition (ii) is `NoPartition`. The paper has `B = (r - 1) L`. -/
structure Test (n m d K B L : ℕ) where
  acc : ℤ → Finset (Fin n) → Prop
  step : ∀ (l : ℤ) (X : Finset (Fin n)) (x y : Fin n), -(B : ℤ) + 1 < l → l ≤ L → X.card = d → ((X ∩ inside n m).card : ℤ) = K + l →
    acc l X → x ∈ X → x.val < m → y ∉ X → m ≤ y.val → acc (l - 1) (insert y (X.erase x))

/-- a shifted family gives a test -/
def Test.ofFamily {n : ℕ} (m d K B L : ℕ) (F : Finset (Finset (Fin n))) (hF : Shifted F) : Test n m d K B L where
  acc _ X := X ∈ F
  step _ X x y _ _ _ _ h hx hxm hy hym := hF X h x y (Fin.lt_def.mpr (by omega)) hx hy

/-- the positions of the `t - 1` holes: the last ones inside -/
def holes (n m t : ℕ) : Finset (Fin n) := univ.filter fun x => m < x.val + t ∧ x.val < m

/-- the last `D` positions; for `D = u + t - 1` the positions of the repeats -/
def reps (n D : ℕ) : Finset (Fin n) := univ.filter fun x => n - D ≤ x.val

/-- the positions of a row at rank `a`: the first `a` inside, the first `d - a - D` outside, and the last `D`. The rows with repeats
have `D = u + t - 1`, the others `D = 0`; for `D = 0` this is `start n m d a`. -/
def rowPos (n m d D a : ℕ) : Finset (Fin n) :=
  univ.filter fun x => (x.val < m ∧ x.val < a ∧ a ≤ d) ∨ (m ≤ x.val ∧ x.val < m + (d - a - D)) ∨ n - D ≤ x.val

namespace Test
variable {n m d K B L : ℕ} (f : Test n m d K B L)

/-- the cutoff `T` of the test along a uniform chain: the largest accepted offset in `(-B, L]`, and `-B` if there is none -/
noncomputable def cut (σ : Equiv.Perm (Fin n)) : ℤ := by
  classical exact -(B : ℤ) + ((Ioc (-(B : ℤ)) L).filter fun l => f.acc l (chain m d σ (rank K l))).card

/-- the cutoff of a row with `D` repeats and a fixed start -/
noncomputable def rowCut (D : ℕ) (σ : Equiv.Perm (Fin n)) : ℤ := by
  classical exact -(B : ℤ) + ((Ioc (-(B : ℤ)) L).filter fun l => f.acc l (σ • rowPos n m d D (rank K l))).card

/-- Condition (ii) for the designation with the holes `H` and the repeats `R`, which lie in the rows of `rep`: the other labels cannot be
divided among `r` rows with accepted offsets of sum one. -/
def NoPartition (r : ℕ) (rep : Finset ℕ) (H R : Finset (Fin n)) : Prop :=
  ¬ ∃ (X : ℕ → Finset (Fin n)) (l : ℕ → ℤ), ∑ i ∈ range r, l i = 1 ∧
    (∀ i < r, -(B : ℤ) < l i ∧ l i ≤ L ∧ (X i).card = d ∧ ((X i ∩ inside n m).card : ℤ) = K + l i ∧ f.acc (l i) (X i)) ∧
    (∀ x ∈ H, ∀ i < r, x ∉ X i) ∧ (∀ x ∈ R, ∀ i < r, x ∈ X i ↔ i ∈ rep) ∧ ∀ x, x ∉ H → x ∉ R → ∃! i, i < r ∧ x ∈ X i

end Test

/-- The mean of `Φ` if the designation has the density `g` against the uniform one, and the free labels are in uniform order: `σ` takes
positions to labels, `σ • holes` are the holes and `σ • reps` the repeats. -/
noncomputable def dmean (n m t u : ℕ) (g : Finset (Fin n) → Finset (Fin n) → ℝ) (Φ : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  avg n m fun σ => g (σ • holes n m t) (σ • reps n (u + t - 1)) * Φ σ

/-- the number of repeats of row `i` -/
def repN (t u : ℕ) (rep : Finset ℕ) (i : ℕ) : ℕ := if i ∈ rep then u + t - 1 else 0

/-- the numbers of §10 -/
structure Frame (r n t u d m K L : ℕ) : Prop where
  hr : 3 ≤ r
  hm : m = t + r * K
  hu : u + n = r * d
  ht : 1 ≤ t
  hL : 1 ≤ L
  /-- the clip is short -/
  hK : (r + 2) * ((r - 1) * L + r) ≤ K
  /-- the repeats are few -/
  he : (r + 2) * ((r - 1) * L + r) + (u + t - 1) + K ≤ d
  htK : t ≤ r * K

end Last
