module

public import TreeSwitchZero.GeometryGeneric

@[expose] public section


/-!
# The degree bounds support deletion and contraction

This discharges Regular for polynomial coefficients satisfying the
scaling tests of GeometryScale. The proof applies even if a label
vanishes or a deletion stops spanning. In both cases the only
admissible coefficient is zero.
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial Finset Submodule Module
noncomputable section
variable {ι K V : Type} [Field K] [DecidableEq ι] [Fintype V]
variable {W : Submodule K (MvPolynomial V K)} {s : Finset ι} {a : ι → MvPolynomial V K}
  {p : MvPolynomial V K →ₗ[K] MvPolynomial V K} {q : MvPolynomial V K} {d : ℕ}

theorem regular [Module.Finite K W] (hp : Retraction W p)
    (ha : ∀ i ∈ s, a i ∈ W) (hq : Generic W s a q) (hd : s.card ≤ d + finrank K W) :
    Regular K s a q (Bounds s a (scale p) d (tests W)) := by
  induction s using Finset.strongInductionOn generalizing W a q p d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact Regular.empty _ _ _
    by_cases htr : ∀ x, Bounds s a (scale p) d (tests W) x → x = 0
    · exact Regular.trivial htr
    obtain ⟨x, hx⟩ := not_forall.mp htr
    obtain ⟨hx, hn⟩ := Classical.not_imp.mp hx
    have nz := hp.nonzero ha hd hx hn
    obtain ⟨h, hh, z, hz, hne⟩ := hq.free hs ha nz (hp.spanning ha hx hn)
    have hl : ∀ i ∈ s, a i ∈ Lin V K := fun i hi => hp.lin (ha i hi)
    obtain ⟨y, hy⟩ := normalized_point (hl h hh) (nz h hh)
    let r := project (a h) y
    have cut : Cut W (a h) r := by
      refine ⟨hp.lin, ha h hh, ?_, fun z hz => ⟨eval y z, project_lin _ _ hz⟩⟩
      rw [show r = project (a h) y from rfl, project_lin _ _ (hl h hh), hy, one_smul, sub_self]
    have lin : scale p (a h) = Polynomial.X * Polynomial.C (a h) := by
      rw [scale_lin p (hl h hh), hp.fix _ (ha h hh), sub_self, map_zero, zero_add]
    refine Regular.step (D := Bounds (s.erase h) a (scale p) (d-1) (tests W))
      (B := Bounds (s.erase h) (r ∘ a) (scale (r.toLinearMap.comp p)) d
        (tests (W.map r.toLinearMap))) hh (nz h hh) z hz hne r cut.kill
      (project_kernel _ _) (fun i => eval y (a i)) (eval y q)
      (fun i hi => project_lin _ _ (hl i (mem_erase.mp hi).2))
      (project_lin _ _ (hp.lin hq.1)) bounds_zero
      (fun _ hU => hU.delete hh (nz h hh) lin)
      (fun _ hU => cut.restrict hh hl hp hU) ?_ ?_
    · apply ih _ (erase_ssubset hh) hp (fun i hi => ha i (mem_erase.mp hi).2) hq.delete
      rw [card_erase_of_mem hh]
      omega
    · apply ih _ (erase_ssubset hh) (cut.retract hp)
        (fun i hi => ⟨_, ha i (mem_erase.mp hi).2, rfl⟩) (hq.contract ha hh cut)
      rw [card_erase_of_mem hh]
      have hdim := cut.rank (nz h hh)
      omega

/-- Equation (10) at the level of the numerator and scalar relations. -/
theorem injective_bounds [Infinite K] (ha : ∀ i ∈ s, a i ∈ Lin V K)
    (hq : Generic (Lin V K) s a q) (hd : s.card ≤ d + finrank K (Lin V K))
    {G : MvPolynomial ι (MvPolynomial V K)}
    (hg : ∀ k, Allowed s (Bounds s a (scale LinearMap.id) d (tests (Lin V K))) k (G.coeff k))
    (hv : Vanishes a (relations K s a q) G) : G = 0 := by
  have : Module.Finite K (Lin V K) := Module.Finite.span_of_finite K (Set.finite_range _)
  have hp : Retraction (Lin V K) LinearMap.id := ⟨le_rfl, fun _ h => h, fun _ _ => rfl⟩
  exact injective (regular hp ha hq hd) hg hv

end
end TreeSwitchZero.Substitution
