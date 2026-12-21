module

public import TreeSwitchZero.ScoreFactor
public import TreeSwitchZero.ShapeCover

@[expose] public section


/-! Reject a shape by exhibiting a factorization into known irreducibles.
Repeated factors use one slot in the bound, regardless of multiplicity. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Visibility TreePilot CensusCheck Finset
open scoped Classical

noncomputable def factorsReal (cs : List (List ℤ)) : ℝ[X] :=
  (cs.map fun c => (monicPoly c).map (algebraMap ℚ ℝ)).prod

lemma from_factor {cs : List (List ℤ)} (known : ∀ c ∈ cs, c ∈ factors)
    {x : ℝ} (h : eval x (factorsReal cs) = 0) :
    ∃ c ∈ cs, monicPoly c = minpoly ℚ x := by
  induction cs with
  | nil => simp [factorsReal] at h
  | cons c cs ih =>
    change eval x ((monicPoly c).map (algebraMap ℚ ℝ) * factorsReal cs) = 0 at h
    rw [eval_mul, mul_eq_zero] at h
    rcases h with h | h
    · refine ⟨c, by simp, minpoly.eq_of_irreducible_of_monic
        (irred _ (known c (by simp))) ?_ (monicPoly_spec _).1⟩
      rwa [eval_map_algebraMap] at h
    · obtain ⟨d,hd,e⟩ := ih (fun k hk => known k (by simp [hk])) h
      exact ⟨d,by simp [hd],e⟩

theorem reject {rs : List Representative} {m : Model} (cs : List (List ℤ))
    (known : ∀ c ∈ cs, c ∈ factors)
    (count : 2 * cs.toFinset.card ≤ Fintype.card m.Node + 1)
    (fac : (matrix m).charpoly = factorsReal cs) : Classified rs m := by
  left
  have sub : blocks (matrix m) ⊆ cs.toFinset.image monicPoly := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    have z := (mem_roots (matrix m).charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    rw [fac] at z
    obtain ⟨c,hc,e⟩ := from_factor known z
    exact mem_image.mpr ⟨c,List.mem_toFinset.mpr hc,e⟩
  exact le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)) count

end TreeSwitchZero.Enumeration
