module

public import Green24.UnitApply
public import Green24.Reduction
public import Green24.ShortCheck
public import Green24.Screen

@[expose] public section

namespace Green24

/-- Only a failed one-width test requires a joint check of the
second binary digits. -/
def Residual (m : Nat) :=
  ∀ h : Profile, h.sum.mass=m → 0 < h.sum.d → h.sum.d ≤ 26 →
    h.sum.d ≤ h.sum.c → ¬ Large h.sum.c h.sum.d → 0 < h.total →
    ∀ u v : Cell, ReducedWindow h m 1 u → ReducedWindow h m 2 v →
    ((Interesting h m 1 u.c ∧ ¬ Screen h m 1 u.c (decide (0 < v.c))) ∨
    (Interesting h m 2 v.c ∧ ¬ Screen h m 2 v.c (decide (0 < u.c)))) → Within h m u v

theorem residual_reduced {m : Nat} (big : 15 ≤ m) (r : Residual m) : ReducedCase m := by
  intro p hm dp sm ord reg pos u v a b w
  by_cases h : Within p m u v
  · exact h
  have q := r p hm dp sm ord reg pos u v a b
  apply screened_pair hm w
  · intro up
    apply Classical.byContradiction
    exact fun bad => h (q (.inl ⟨reduced_interesting hm big ord a up,bad⟩))
  · intro vp
    apply Classical.byContradiction
    exact fun bad => h (q (.inr ⟨reduced_interesting hm big ord b vp,bad⟩))

theorem maximum_of_residual (r : ∀ m, 15 ≤ m → m ≤ 250 → Residual m)
    (n : Nat) (hn : 1 ≤ n) : Maximum n (target n) :=
  maximum_of_finite (fun m lo hi =>
    finite_reduced realGap Short.allChecks lo (residual_reduced lo (r m lo hi))) n hn


def Pending (m : Nat) :=
  ∀ h : Profile, h.sum.mass=m → 2 ≤ h.sum.d → h.sum.d ≤ 21 →
    3*h.sum.d ≤ 2*h.sum.c → ¬ Large h.sum.c h.sum.d → 0 < h.total →
    ∀ u v : Cell, ReducedWindow h m 1 u → ReducedWindow h m 2 v →
    ((Interesting h m 1 u.c ∧ ¬ Screen h m 1 u.c (decide (0 < v.c))) ∨
    (Interesting h m 2 v.c ∧ ¬ Screen h m 2 v.c (decide (0 < u.c)))) → Within h m u v

theorem pending_range {c d : Nat} (lo : 2 ≤ d) (hi : d ≤ 26)
    (ratio : 3*d ≤ 2*c) (reg : ¬ Large c d) : d ≤ 21 ∧ c+d ≤ 242 := by
  unfold Large at reg
  have le : d ≤ 21 := by
    by_cases a : 22 ≤ d
    · have := Nat.mul_le_mul (show 33 ≤ c by omega) a
      omega
    omega
  refine ⟨le,?_⟩
  rcases (show d=2 ∨ d=3 ∨ 4 ≤ d by omega) with rfl|rfl|f
  · omega
  · omega
  by_cases a : 180 ≤ c
  · have := Nat.mul_le_mul a f
    omega
  omega

theorem residual_of_pending (t : ∀ m, 15 ≤ m → m ≤ 242 → Pending m)
    (m : Nat) (lo : 15 ≤ m) (_hi : m ≤ 250) : Residual m := by
  intro h hm dp small ord reg pos u v a b fail
  have p : 0 < u.c+v.c := by
    rcases fail with f|f <;> have := f.1.1 <;> omega
  by_cases one : h.sum.d=1
  · exact Unit.unit_case lo hm one a b p
  have ratio : 3*h.sum.d ≤ 2*h.sum.c := fail.elim (fun f => f.1.2.2.2.1) (fun f => f.1.2.2.2.1)
  obtain ⟨le,hi⟩ := pending_range (by omega) small ratio reg
  rw [← Cell.mass,hm] at hi
  exact t m lo hi h hm (by omega) le ratio reg pos u v a b fail

theorem maximum_of_pending (t : ∀ m, 15 ≤ m → m ≤ 242 → Pending m)
    (n : Nat) (hn : 1 ≤ n) : Maximum n (target n) :=
  maximum_of_residual (residual_of_pending t) n hn

end Green24
