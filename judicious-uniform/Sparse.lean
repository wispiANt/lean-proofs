module

public import ColourRange

@[expose] public section

namespace AllColours

/-- Odds needed by the recursion using floor (3k/7) for odd colour counts. -/
def Needed (t : ℝ) : Prop := t ≤ 3/2 ∨ t = 14/9 ∨ t = 8/5 ∨ t = 7/4 ∨ t = 2

theorem recurse_sparse {r : ℕ} (eq : TwoColours.Balanced r) (un : ∀ a b, Large.Split a b → Needed (a/b) → Split r a b)
    (h : ℕ) (hh : 1 ≤ h) : Colour r h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases h1 : h = 1
    · subst h
      exact one r
    let v := if h % 2 = 0 then h / 2 else 3*h/7
    let u := h-v
    have hv : 1 ≤ v := by unfold v; split <;> omega
    have hu : 1 ≤ u := by unfold u v; split <;> omega
    have sum : u+v = h := by omega
    rw [← sum]
    refine join hu hv ?_ (ih u (by omega) hu) (ih v (by omega) hv)
    rw [sum]
    have vp : (0:ℝ) < v := by exact_mod_cast hv
    have up : (0:ℝ) < u := by exact_mod_cast hu
    have hp : (0:ℝ) < h := by exact_mod_cast hh
    have s : (u:ℝ)+v = h := by exact_mod_cast sum
    by_cases even : h % 2 = 0
    · have uv : u = v := by unfold u v; simp [even]; omega
      rw [uv, show (v:ℝ)/h = 1/2 by rw [uv] at s; field_simp; linarith]
      unfold Split
      simpa only [TwoColours.Balanced,div_pow,one_pow] using eq
    · have bounds : 4*v ≤ 3*u ∧ u ≤ 2*v ∧
          (2*u ≤ 3*v ∨ 9*u = 14*v ∨ 5*u = 8*v ∨ 4*u = 7*v ∨ u = 2*v) := by
        unfold u v
        simp only [ite_eq_right even]
        by_cases h35 : 35 ≤ h
        · exact ⟨by omega,by omega,.inl (by omega)⟩
        have : h = 3 ∨ h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 11 ∨ h = 13 ∨ h = 15 ∨
            h = 17 ∨ h = 19 ∨ h = 21 ∨ h = 23 ∨ h = 25 ∨ h = 27 ∨ h = 29 ∨
            h = 31 ∨ h = 33 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have lo : 4*(v:ℝ) ≤ 3*u := by exact_mod_cast bounds.1
      have hi : (u:ℝ) ≤ 2*v := by exact_mod_cast bounds.2.1
      refine un _ _ ⟨by positivity,by positivity,?_,?_,?_⟩ ?_
      · rw [← add_div,s,div_self hp.ne']
      · rw [div_div_div_cancel_right₀ hp.ne']
        apply (le_div_iff₀ vp).mpr
        linarith
      · rw [div_div_div_cancel_right₀ hp.ne']
        exact (div_le_iff₀ vp).mpr hi
      · rw [div_div_div_cancel_right₀ hp.ne']
        have hx : 2*(u:ℝ) ≤ 3*v ∨ 9*(u:ℝ) = 14*v ∨ 5*(u:ℝ) = 8*v ∨
            4*(u:ℝ) = 7*v ∨ (u:ℝ) = 2*v := by exact_mod_cast bounds.2.2
        simp only [Needed,div_le_iff₀ vp,div_eq_iff vp.ne']
        rcases hx with h|h|h|h|h
        · exact .inl (by linarith)
        · exact .inr (.inl (by linarith))
        · exact .inr (.inr (.inl (by linarith)))
        · exact .inr (.inr (.inr (.inl (by linarith))))
        · exact .inr (.inr (.inr (.inr h)))

theorem colour_sparse {r : ℕ} (hr : 4 ≤ r) (eq : TwoColours.Balanced r)
    (un : ∀ a b, Large.Split a b → Needed (a/b) → UnequalScalar r a b)
    (k : ℕ) (hk : 1 ≤ k) : Colour r k := by
  apply recurse_sparse eq _ k hk
  intro a b s n
  have ha := s.ha
  have hb := s.hb
  have H := un a b s n
  have ht := clock_of_bill hb (bills ha (intersections_of_scalar H))
  exact of_common (by omega) ha hb (traces ha hb
    (of_terminal hr ha hb (by linarith [s.lo]) (terminal hr ha hb (process ht))))

end AllColours
