module

public import TreeSwitchZero.VisibilityIrred

@[expose] public section


/-! Kronecker's method for the extra factors encountered during enumeration.
For a hypothetical monic integer divisor q, recursively strip Newton coefficients
at distinct small integers. At a sample z, the possible values of q(z) are
signed divisors of the polynomial value. At the leaves the interpolant is
monic of degree zero, so one further failed divisibility excludes it. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Visibility

def signed (w : ℤ) : List ℤ :=
  ((List.range (2 * w.natAbs + 1)).map fun i : ℕ => (i : ℤ) - w.natAbs).filter
    fun y => decide (y ∣ w)

private theorem in_signed {y w : ℤ} (hy : y ∣ w) (hw : w ≠ 0) : y ∈ signed w := by
  have h := Int.natAbs_le_of_dvd_ne_zero hy hw
  unfold signed
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(y + w.natAbs).toNat,by rw [List.mem_range]; omega,by omega⟩,
    decide_eq_true hy⟩

def probes : List ℤ := [0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6]

def exclude (f : ℤ → ℤ) : ℕ → List ℤ → (ℤ → ℤ) → (ℤ → ℤ) → Bool
  | 0, _, a, b => [2,-2,3,-3,0,1,-1,4,-4,5,-5,6,-6].any fun x => decide (¬(a x + b x) ∣ f x)
  | _ + 1, [], _, _ => false
  | d + 1, z :: zs, a, b =>
    decide (a z ≠ 0) && decide (f z ≠ 0) && (signed (f z)).all fun y =>
      decide (¬a z ∣ y - b z) ||
        exclude f d zs (fun x => a x * (x-z)) (fun x => a x * ((y - b z) / a z) + b x)

private theorem exclude_sound (f : ℤ → ℤ) (d : ℕ) (zs : List ℤ) (a b : ℤ → ℤ)
    (h : exclude f d zs a b = true) (q : ℤ[X]) (hm : q.Monic) (hd : q.natDegree = d)
    (ev : ∀ x : ℤ, a x * eval x q + b x ∣ f x) : False := by
  induction d generalizing zs a b q with
  | zero =>
    simp only [exclude,List.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨x,_,hx⟩ := h
    apply hx
    simpa [eq_one_of_monic_natDegree_zero hm hd] using ev x
  | succ d ih =>
    cases zs with
    | nil => simp [exclude] at h
    | cons z zs =>
      simp only [exclude,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        Bool.or_eq_true] at h
      obtain ⟨⟨ha,hf⟩,all⟩ := h
      have k := all _ (in_signed (ev z) hf)
      rw [add_sub_cancel_right, Int.mul_ediv_cancel_left _ ha] at k
      have h' := k.resolve_left (not_not.mpr (dvd_mul_right _ _))
      refine ih zs _ _ h' (q /ₘ (X-C z)) ?_ ?_ ?_
      · rw [Monic,leadingCoeff_divByMonic_X_sub_C _ _ z]
        · exact hm
        · rw [degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast Nat.succ_ne_zero d
      · rw [natDegree_divByMonic q (monic_X_sub_C z), natDegree_X_sub_C, hd]
        omega
      · intro x
        have e := congrArg (eval x) (X_sub_C_mul_divByMonic_eq_sub_modByMonic q z)
        rw [modByMonic_X_sub_C_eq_C_eval,eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_C] at e
        rw [mul_assoc, e, mul_sub]
        convert ev x using 1
        ring

def primality (cs : List ℤ) : Bool :=
  decide (0 < cs.length) && (List.range (cs.length / 2)).all fun i =>
    exclude (value cs) (i+1) probes (fun _ => 1) (fun _ => 0)

theorem primality_sound (cs : List ℤ) (h : primality cs = true) :
    Irreducible (monicPoly cs) := by
  simp only [primality,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨hm,hd,he,ev⟩ := int_spec cs
  have ne : intPoly cs ≠ 1 := by
    intro e
    rw [e,natDegree_one] at hd
    omega
  rw [← he, ← hm.irreducible_iff_irreducible_map_fraction_map,
    hm.irreducible_iff_lt_natDegree_lt ne]
  intro q hq hdeg dvd
  rw [Finset.mem_Ioc, hd] at hdeg
  refine exclude_sound _ _ _ _ _ (h.2 (q.natDegree-1) (by omega)) q hq (by omega) ?_
  intro z
  rw [one_mul,add_zero, ← ev]
  exact eval_dvd dvd

end TreeSwitchZero.Enumeration
