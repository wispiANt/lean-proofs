module

public import BollobasScott.RankFourFull.Chain

@[expose] public section

namespace BollobasScott.RankFour.Full.Chain
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 3200000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {r : V → State V → ℝ} {μ ν : State V → ℝ}

/-- Every state is accessible by coordinate flips. -/
lemma connected {p : State V → Prop} {s : State V} (start : p s)
    (step : ∀ i t, p t → p (flip i t)) (t : State V) : p t := by
  suffices ∀ A : Finset V, ∀ w : State V, (∀ i ∉ A, w i = s i) → p w from
    this univ t (by simp)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro w eq
    have e : w = s := funext fun i => eq i (notMem_empty i)
    exact e.symm ▸ start
  | @insert i A _ ih =>
    intro w eq
    by_cases e : w i = s i
    · apply ih
      intro j hj
      by_cases ji : j = i
      · exact ji.symm ▸ e
      exact eq j (by simp [ji,hj])
    have h : p (flip i w) := by
      apply ih
      intro j hj
      by_cases ji : j = i
      · subst j
        simp only [flip]
        have a : w i = 0 ∨ w i = 1 := by omega
        have b : s i = 0 ∨ s i = 1 := by omega
        rcases a with a|a <;> rcases b with b|b <;> simp_all
      simpa only [flip,ite_eq_right ji] using eq j (by simp [ji,hj])
    simpa only [flip_twice] using step i _ h

lemma zero_all (lo : ∀ i s, 0 < r i s) (nn : ∀ s, 0 ≤ μ s) (h : balanced r μ)
    {s : State V} (z : μ s = 0) : ∀ t, μ t = 0 := by
  apply connected (p := fun t => μ t = 0) z
  intro i t ht
  have eq := h t
  simp only [flux,ht,zero_mul,sub_zero] at eq
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (nn (flip j t)) (lo j _).le)).mp eq i (mem_univ i)
  exact (mul_eq_zero.mp e).resolve_right (lo i _).ne'

theorem positive (lo : ∀ i s, 0 < r i s) (m : μ ∈ simplex V) (h : balanced r μ) :
    ∀ s, 0 < μ s := by
  intro s
  apply lt_of_le_of_ne (m.1 s)
  intro e
  have a := m.2
  simp [zero_all lo m.1 h e.symm] at a

theorem unique (lo : ∀ i s, 0 < r i s) (m : μ ∈ simplex V) (n : ν ∈ simplex V)
    (h : balanced r μ) (g : balanced r ν) : μ = ν := by
  have pos := positive lo n g
  obtain ⟨s,_,min⟩ := exists_min_image univ (fun t => μ t / ν t) univ_nonempty
  let q := μ s / ν s
  let w := fun t => 1*μ t + (-q)*ν t
  have nn (t) : 0 ≤ w t := by
    have a : q ≤ μ t / ν t := min t (mem_univ _)
    unfold w
    linarith only [(le_div_iff₀ (pos t)).mp a]
  have bal : balanced r w := by
    intro t
    rw [show w = _ from rfl,flux_linear,h t,g t]
    ring
  have eq : w s = 0 := by
    unfold w q
    rw [neg_mul,div_mul_cancel₀ _ (pos s).ne']
    ring
  have id (t) : μ t = q * ν t := by
    have z := zero_all lo nn bal eq t
    unfold w at z
    linarith
  have norm := m.2
  simp only [id,← mul_sum,n.2,mul_one] at norm
  funext t
  rw [id,norm,one_mul]

lemma balance_of_stationary {l B : V → ℝ} {u : State V → ℝ}
    (h : Stationary l B u μ) : balanced (jump l B u) μ := by
  intro s
  have test := h.invariant fun t => if t = s then 1 else 0
  rw [duality] at test
  simpa using test

theorem stationary_unique {l B : V → ℝ} {u : State V → ℝ}
    (pos : ∀ i s, 0 < jump l B u i s)
    (h : Stationary l B u μ) (g : Stationary l B u ν) : μ = ν :=
  unique pos ⟨h.nn,h.mass⟩ ⟨g.nn,g.mass⟩ (balance_of_stationary h) (balance_of_stationary g)

end
end BollobasScott.RankFour.Full.Chain
