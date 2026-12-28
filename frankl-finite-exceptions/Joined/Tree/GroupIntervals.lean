module

public import Joined.Tree.CompletedRoot
public import Joined.Tree.GroupSizes

@[expose] public section

namespace WindowTree

/-- Number of rows in a contiguous interval of the list of groups.
The first rem groups have one extra row each. -/
def groupIntervalRows (q rem start count : ℕ) : ℕ :=
  q * count + (min rem (start + count) - min rem start)

theorem groupIntervalRows_add (q rem start a b : ℕ) :
    groupIntervalRows q rem start (a + b) =
      groupIntervalRows q rem start a + groupIntervalRows q rem (start + a) b := by
  have h₁ : min rem start ≤ min rem (start+a) := min_le_min_left _ (by omega)
  have h₂ : min rem (start+a) ≤ min rem (start+a+b) := min_le_min_left _ (by omega)
  simp only [groupIntervalRows, Nat.mul_add]
  omega

theorem groupIntervalRows_bounds (q rem start count : ℕ) :
    q * count ≤ groupIntervalRows q rem start count ∧
      groupIntervalRows q rem start count ≤ (q + 1) * count := by
  simp only [groupIntervalRows, Nat.add_mul, one_mul]
  omega

theorem groupIntervalRows_all {r q : ℕ} (hq : 0 < q) (hr : q*q ≤ r) :
    groupIntervalRows q (r % q) 0 (r / q) = r := by
  have hmod : r % q ≤ r / q := (Nat.mod_lt _ hq).le.trans
    ((Nat.le_div_iff_mul_le hq).mpr hr)
  simp [groupIntervalRows, min_eq_left hmod, Nat.div_add_mod]

/-- The top two halves of the bisection each have enough groups for the
three-fifths row bound. -/
theorem grouped_root_halves {r q : ℕ} (hq : 20 ≤ q) (hr : q*q ≤ r) :
    let n := r / q
    let l := n / 2
    let rr := n - l
    let b₁ := groupIntervalRows q (r % q) 0 l
    let b₂ := groupIntervalRows q (r % q) l rr
    b₁ + b₂ = r ∧ 5*b₁ ≤ 3*r ∧ 5*b₂ ≤ 3*r := by
  intro n l rr b₁ b₂
  have hq' : 0 < q := by omega
  have hn : q ≤ n := (Nat.le_div_iff_mul_le hq').mpr hr
  have hsum : b₁ + b₂ = r := by
    dsimp only [b₁, b₂]
    have h := groupIntervalRows_add q (r % q) 0 l rr
    simp only [Nat.zero_add] at h
    rw [← h, show l + rr = n by dsimp [l, rr]; omega]
    exact groupIntervalRows_all hq' hr
  refine ⟨hsum, ?_⟩
  rw [← hsum]
  exact grouped_root_size hq (show 10 ≤ l by dsimp [l]; omega)
    (show 10 ≤ rr by dsimp [rr,l]; omega) (show l ≤ rr+1 by dsimp [rr,l]; omega)
    (show rr ≤ l+1 by dsimp [rr,l]; omega) (groupIntervalRows_bounds _ _ _ _)
    (groupIntervalRows_bounds _ _ _ _)

/-- The root threshold fits within the available inside slack after
deleting the first floor(0.002 r) labels. -/
theorem root_threshold_after_deletion {r t J q : ℕ} (hJ : 0 < J)
    (hq : 1000*J < q) (hr : 1000 ≤ r) (ht : r ≤ 100*t) :
    J*r/q + 1 ≤ t - r/500 := by
  let z := J*r/q
  have hmul : q*z ≤ J*r := by
    rw [Nat.mul_comm q]
    exact Nat.div_mul_le_self _ _
  have hmul' : J * (1000*z) ≤ J*r := by
    calc
      _ = (1000*J)*z := by ring
      _ ≤ q*z := Nat.mul_le_mul_right _ hq.le
      _ ≤ _ := hmul
  have hz : 1000*z ≤ r := Nat.le_of_mul_le_mul_left hmul' hJ
  have hdel : (r/500)*500 ≤ r := Nat.div_mul_le_self _ _
  omega

end WindowTree
