module

public import SarvateZhang.Alloc

@[expose] public section

namespace SarvateZhang

/-- The finite certificate box suffices when the two period witnesses
are available. The first period is saturated, and the second consists
entirely of triangles. -/
theorem newPairPartition_of_box_invariant {s edges quota period rise vertical : ℕ}
    {P : Shape → Prop} (hedges : 0 < edges) (hrise : 0 < rise)
    (hvertical : 0 < vertical) (heven : vertical % 2 = 0)
    (hparity : period % 2 = rise % 2)
    (hsaturated : quota * period = edges * rise)
    (htriangles : (edges * vertical) % 3 = 0)
    (hsatPartition : NewPairPartition rise s period P)
    (hvertPartition : NewPairPartition vertical s 0 P)
    (I : ℕ → ℕ → Prop)
    (hIperiod : ∀ m k, period ≤ m → rise ≤ k → I m k → I (m - period) (k - rise))
    (hIvertical : ∀ m k, vertical ≤ k → I m k → I m (k - vertical))
    (hbox : ∀ m k, m < period → k < rise + vertical →
      m % 2 = k % 2 → quota * m ≤ edges * k →
      (quota * m) % 3 = (edges * k) % 3 → I m k → NewPairPartition k s m P)
    (m k : ℕ) (hpar : m % 2 = k % 2) (hcost : quota * m ≤ edges * k)
    (hmod : (quota * m) % 3 = (edges * k) % 3) (hI : I m k) : NewPairPartition k s m P := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases hm : period ≤ m
    · have hle : edges * rise ≤ edges * k := by
        rw [← hsaturated]
        exact le_trans (Nat.mul_le_mul_left quota hm) hcost
      have hk := Nat.le_of_mul_le_mul_left hle hedges
      have hcost' : quota * (m - period) ≤ edges * (k - rise) := by
        rw [Nat.mul_sub, Nat.mul_sub, hsaturated]
        omega
      have hmod' : (quota * (m - period)) % 3 = (edges * (k - rise)) % 3 := by
        rw [Nat.mul_sub, Nat.mul_sub, hsaturated]
        have hb := Nat.mul_le_mul_left edges hk
        have ha : edges * rise ≤ quota * m :=
          hsaturated ▸ Nat.mul_le_mul_left quota hm
        omega
      have hpart := ih (k - rise) (by omega) (m - period) (by omega) hcost' hmod' (hIperiod m k hm hk hI)
      simpa [Nat.add_sub_of_le hm, Nat.add_sub_of_le hk] using hsatPartition.add hpart
    · by_cases hk : k < rise + vertical
      · exact hbox m k (by omega) hk hpar hcost hmod hI
      · have hbound : rise ≤ k - vertical := by omega
        have hcost' : quota * m ≤ edges * (k - vertical) := calc
          _ ≤ quota * period := Nat.mul_le_mul_left quota (by omega)
          _ = edges * rise := hsaturated
          _ ≤ _ := Nat.mul_le_mul_left edges hbound
        have hmod' : (quota * m) % 3 = (edges * (k - vertical)) % 3 := by
          rw [Nat.mul_sub]
          have hb := Nat.mul_le_mul_left edges (show vertical ≤ k by omega)
          omega
        have hpart := ih (k - vertical) (by omega) m (by omega) hcost' hmod' (hIvertical m k (by omega) hI)
        simpa [Nat.add_sub_of_le (show vertical ≤ k by omega)] using hvertPartition.add hpart

/-- The box lift with no extra congruence restrictions. -/
theorem newPairPartition_of_box {s edges quota period rise vertical : ℕ}
    {P : Shape → Prop} (hedges : 0 < edges) (hrise : 0 < rise)
    (hvertical : 0 < vertical) (heven : vertical % 2 = 0)
    (hparity : period % 2 = rise % 2)
    (hsaturated : quota * period = edges * rise)
    (htriangles : (edges * vertical) % 3 = 0)
    (hsatPartition : NewPairPartition rise s period P)
    (hvertPartition : NewPairPartition vertical s 0 P)
    (hbox : ∀ m k, m < period → k < rise + vertical →
      m % 2 = k % 2 → quota * m ≤ edges * k →
      (quota * m) % 3 = (edges * k) % 3 → NewPairPartition k s m P)
    (m k : ℕ) (hpar : m % 2 = k % 2) (hcost : quota * m ≤ edges * k)
    (hmod : (quota * m) % 3 = (edges * k) % 3) : NewPairPartition k s m P :=
  newPairPartition_of_box_invariant hedges hrise hvertical heven hparity hsaturated htriangles
    hsatPartition hvertPartition (fun _ _ => True) (by simp) (by simp)
    (fun m k hm hk hp hb hc _ => hbox m k hm hk hp hb hc) m k hpar hcost hmod trivial

/-- A combination of certified generators proves a partition at the sum of
their group counts and indices. -/
theorem newPairPartition_of_combination {s : ℕ} {P : Shape → Prop}
    (generators : List (ℕ × ℕ))
    (certified : ∀ g ∈ generators, NewPairPartition g.2 s g.1 P)
    (plan : List ℕ) (hplan : plan.all (· < generators.length) = true) :
    NewPairPartition (plan.map (fun i => (generators.getD i (0, 0)).2)).sum s
      (plan.map (fun i => (generators.getD i (0, 0)).1)).sum P := by
  induction plan with
  | nil => exact NewPairPartition.zero
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hplan
    have hmem : generators.getD i (0, 0) ∈ generators := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplan.1]
      exact List.getElem_mem ..
    exact (certified _ hmem).add (ih hplan.2)

/-- An individual finite box check validates the generator indices together
with the total number of allocations and the total index. -/
def KernelCombination (generators : List (ℕ × ℕ)) (plan : List ℕ) (m k : ℕ) : Prop :=
  plan.all (· < generators.length) = true ∧
    (plan.map (fun i => (generators.getD i (0, 0)).1)).sum = m ∧
    (plan.map (fun i => (generators.getD i (0, 0)).2)).sum = k

instance (generators : List (ℕ × ℕ)) (plan : List ℕ) (m k : ℕ) :
    Decidable (KernelCombination generators plan m k) := by
  unfold KernelCombination
  infer_instance

theorem KernelCombination.partition {s m k : ℕ} {P : Shape → Prop}
    {generators : List (ℕ × ℕ)} {plan : List ℕ}
    (h : KernelCombination generators plan m k)
    (certified : ∀ g ∈ generators, NewPairPartition g.2 s g.1 P) :
    NewPairPartition k s m P := by
  obtain ⟨ha, hm, hk⟩ := h
  simpa only [hm, hk] using newPairPartition_of_combination generators certified plan ha

#print axioms newPairPartition_of_box

end SarvateZhang
