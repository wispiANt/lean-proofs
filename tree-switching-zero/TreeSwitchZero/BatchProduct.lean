module

public import TreeSwitchZero.BatchFilter

@[expose] public section


/-! Certificates of factorization. Agreement at n+1 distinct points
determines the two polynomials of degree at most n. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Visibility TreePilot CensusCheck Finset
open scoped Classical

theorem product_eval (cs : List (List ℤ)) (x : ℤ) :
    eval (x : ℝ) (factorsReal cs) = (((cs.map fun c => value c x).prod : ℤ) : ℝ) := by
  induction cs with
  | nil => simp [factorsReal]
  | cons c cs ih =>
    change eval (x : ℝ) ((monicPoly c).map (algebraMap ℚ ℝ) * factorsReal cs) = _
    rw [eval_mul, ih, ← (int_spec _).2.2.1, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, List.map_cons, List.prod_cons, Int.cast_mul,
      ← (int_spec _).2.2.2]
    congr 1
    rw [eval_map]
    exact eval₂_at_apply (algebraMap ℤ ℝ) x

theorem product_deg (cs : List (List ℤ)) :
    (factorsReal cs).natDegree ≤ (cs.map List.length).sum := by
  induction cs with
  | nil => simp [factorsReal]
  | cons c cs ih =>
    change ((monicPoly c).map (algebraMap ℚ ℝ) * factorsReal cs).natDegree ≤ _
    simp only [List.map_cons, List.sum_cons]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_map_le.trans_eq (monicPoly_spec c).2) ih)

def confirms (n : ℕ) (t : Shape) (cs : List (List ℤ)) : Bool :=
  decide ((cs.map List.length).sum ≤ n) &&
  (List.range (n+1)).all fun x =>
    decide ((score (x : ℤ) t).1 = (cs.map fun c => value c x).prod)

theorem confirms_sound {n : ℕ} (t : Shape) (cs : List (List ℤ))
    (hn : Fintype.card (model t).Node = n)
    (h : confirms n t cs = true) : (matrix (model t)).charpoly = factorsReal cs := by
  simp only [confirms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (n+1) => ((i.val : ℤ) : ℝ))
    (fun i j e => Fin.ext (by dsimp at e; exact_mod_cast e))
  · intro i
    rw [product_eval, ← h.2 i.val i.isLt, score_charpoly]
    have e := congrArg Prod.fst (score_map (evalRingHom ((i.val : ℤ) : ℝ)) X t)
    have d := congrArg Prod.fst (score_map (algebraMap ℤ ℝ) (i.val : ℤ) t)
    simp at e d
    exact e.trans d.symm
  · rw [Fintype.card_fin, Matrix.charpoly_natDegree_eq_dim, hn]
    exact Nat.lt_succ_of_le (max_le le_rfl ((product_deg cs).trans h.1))

private theorem find_factor {cs : List (List ℤ)}
    (known : ∀ c ∈ cs, Irreducible (monicPoly c))
    {x : ℝ} (h : eval x (factorsReal cs) = 0) :
    ∃ c ∈ cs, monicPoly c = minpoly ℚ x := by
  induction cs with
  | nil => simp [factorsReal] at h
  | cons c cs ih =>
    change eval x ((monicPoly c).map (algebraMap ℚ ℝ) * factorsReal cs) = 0 at h
    rw [eval_mul, mul_eq_zero] at h
    rcases h with h | h
    · refine ⟨c, by simp, minpoly.eq_of_irreducible_of_monic
        (known c (by simp)) ?_ (monicPoly_spec _).1⟩
      rwa [eval_map_algebraMap] at h
    · obtain ⟨d,hd,e⟩ := ih (fun k hk => known k (by simp [hk])) h
      exact ⟨d,by simp [hd],e⟩

theorem reject_product {rs : List Representative} {t : Shape} {n : ℕ} (cs : List (List ℤ))
    (hn : Fintype.card (model t).Node = n)
    (known : ∀ c ∈ cs, Irreducible (monicPoly c))
    (count : 2 * cs.toFinset.card ≤ n + 1)
    (fac : confirms n t cs = true) : Classified rs (model t) := by
  left
  have sub : blocks (matrix (model t)) ⊆ cs.toFinset.image monicPoly := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    have z := (mem_roots (matrix (model t)).charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    rw [confirms_sound t cs hn fac] at z
    obtain ⟨c,hc,e⟩ := find_factor known z
    exact mem_image.mpr ⟨c,List.mem_toFinset.mpr hc,e⟩
  rw [hn]
  exact le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)) count

end TreeSwitchZero.Enumeration
