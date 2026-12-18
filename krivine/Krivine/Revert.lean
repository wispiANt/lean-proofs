module
public import Krivine.Reciprocal

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries Metric

def rev (P : PowerSeries ℂ) : PowerSeries ℂ :=
  open Classical in if h : IsUnit (coeff 1 P) then P.substInvOfIsUnit h else 0

theorem rev_spec (P : PowerSeries ℂ) (h0 : constantCoeff P = 0) (h1 : coeff 1 P = 1) :
    constantCoeff (rev P) = 0 ∧ subst (rev P) P = X ∧ subst P (rev P) = X := by
  have hu : IsUnit (coeff 1 P) := by rw [h1]; exact isUnit_one
  rw [rev, dite_eq_left hu]
  exact ⟨constantCoeff_substInvOfIsUnit _ _, subst_substInvOfIsUnit_right _ h0 hu,
    subst_substInvOfIsUnit_left _ h0 hu⟩

theorem substitute_inverse {G : ℂ → ℂ} {P : PowerSeries ℂ}
    (h : Good G) (hp : constantCoeff P = 0) (hp1 : coeff 1 P = 1)
    (hjet : jet G = subst (jet Complex.sin) P) :
    rev P = subst (rev (jet G)) (jet Complex.sin) := by
  obtain ⟨hz,_,_⟩ := rev_spec (jet G) ((jet_zero G).trans h.zero) h.linear
  have hs := HasSubst.of_constantCoeff_zero' hz
  have ht := HasSubst.of_constantCoeff_zero' hp
  have hh : subst (subst (rev (jet G)) (jet Complex.sin)) P = X := by
    rw [← subst_comp_subst_apply sin_subst hs, ← hjet]
    exact (rev_spec (jet G) ((jet_zero G).trans h.zero) h.linear).2.1
  have hq : HasSubst (subst (rev (jet G)) (jet Complex.sin)) := by
    apply HasSubst.of_constantCoeff_zero'
    have he := constantCoeff_subst_of_constantCoeff_zero hz (jet Complex.sin)
    rw [sin_const, map_zero] at he
    exact he
  have he := congrArg (subst (subst (rev (jet G)) (jet Complex.sin)))
    (rev_spec P hp hp1).2.2
  rw [subst_comp_subst_apply ht hq, hh, X_subst, subst_X hq] at he
  exact he

theorem formula {G : ℂ → ℂ} {P : PowerSeries ℂ}
    (h : Good G) (hp : constantCoeff P = 0) (hp1 : coeff 1 P = 1)
    (hjet : jet G = subst (jet Complex.sin) P) (n : ℕ) :
    ((n:ℂ)+1) * coeff (n+1) (rev P) =
    coeff n (jet (Complex.cos * quotient G ^ (n+1))) := by
  obtain ⟨hz,hr,hl⟩ := rev_spec (jet G) ((jet_zero G).trans h.zero) h.linear
  rw [substitute_inverse h hp hp1 hjet, jet_prod Complex.analyticAt_cos
    (h.q_analytic (by simp [Real.pi_pos]))]
  exact lagrange _ _ _ _ _ jet_sin hz h.q_coeff h.q_jet hr hl n

theorem jet_bound {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DiffContOnCl ℂ f (ball 0 r)) (hb : ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ M)
    (n : ℕ) : ‖coeff n (jet f)‖ ≤ M / r^n := by
  rw [jet, coeff_mk, norm_div, Complex.norm_natCast]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd hb
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial), ← mul_div_right_comm, mul_comm M]
  exact h

end Krivine
