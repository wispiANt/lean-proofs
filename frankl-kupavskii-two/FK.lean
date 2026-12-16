module

public import FK.AllLayers
public import FK.Critical
public import FK.Small

@[expose] public section

/-!
# Frankl–Kupavskii Conjecture 2 at matching number two

The ground set is zero-based. `FK.bound` is the maximum over the candidates
in (10) of arXiv:1607.06126v3. `FK.sharpSize` evaluates it by binomial
coefficients alone. The theorem `FK.greatest` includes attainment.
-/

open Finset
namespace FK

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- The numerical upper bound, including every nonvacuous ground-set size. -/
theorem upper (h : Admissible k F) : F.card ≤ sharpSize n k :=
  all_layers Finite.upper10 Finite.upper11 Finite.upper12 Finite.upper13
    Finite.upper14 Finite.upper15 Finite.upper16 Finite.upper17 Finite.upper19
    critical h.parameters.1 h.parameters.2 F h

/-- Matching number at most two suffices when a disjoint partner can be added. -/
theorem upper_of_noThree (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hu : ∀ X ∈ F, X.card = k) (ht : EMC.NoThree F)
    (he : ∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ F, Disjoint X T) :
    F.card ≤ sharpSize n k := by
  rcases extend_or_cover (by omega) hn hu ht with ⟨G,hG,h⟩ | ⟨a,b,hab,cov⟩
  · exact (card_le_card hG).trans (upper h)
  · obtain ⟨X,hX,hd⟩ := he {a,b} (by simp [hab])
    rcases cov X hX with ha|hb
    · exact (disjoint_left.mp hd ha (by simp)).elim
    · exact (disjoint_left.mp hd hb (by simp)).elim

/-- Attainment and the upper bound for the original list of candidates. -/
theorem greatest (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    IsGreatest {b : ℕ | ∃ G : Finset (Finset (Fin n)), Admissible k G ∧ G.card = b}
      (bound n k) := by
  rcases lt_or_ge n (3*k) with hl|hl
  · rw [bound_below hk hn hl]
    exact below_greatest hk hn hl
  refine ⟨attained hk hl,?_⟩
  rintro _ ⟨G,h,rfl⟩
  exact (upper h).trans (sharpSize_le_bound hk hn)

theorem bound_eq_sharpSize (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    bound n k = sharpSize n k := by
  obtain ⟨G,hG,hc⟩ := (greatest hk hn).1
  exact le_antisymm (hc.symm.trans_le (upper hG)) (sharpSize_le_bound hk hn)

theorem sharp (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    IsGreatest {b : ℕ | ∃ G : Finset (Finset (Fin n)), Admissible k G ∧ G.card = b}
      (sharpSize n k) :=
  bound_eq_sharpSize hk hn ▸ greatest hk hn

/-- Above the diagonal, the two explicit constructions suffice. -/
theorem two_candidates (hk : 2 ≤ k) (hn : 3*k < n) :
    bound n k = max (hmSize n k) (A n k 2).card := by
  apply le_antisymm
  · rw [bound_eq_sharpSize hk (by omega), sharpSize, ite_eq_right (by omega : ¬ n < 3*k),
      ite_eq_right hn.ne', card_A_two hk (by omega)]
    split
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact max_le (le_max_left _ _) (A_le_bound n le_rfl hk)

end FK
