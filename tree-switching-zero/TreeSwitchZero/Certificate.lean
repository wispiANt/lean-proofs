module

public import TreeSwitchZero.Transfer

@[expose] public section


namespace TreePilot
open TreeSwitch Matrix Polynomial
variable {V : Type} [Fintype V] [DecidableEq V]

/-- If a column has d independent powers, no monic polynomial of
degree below d kills it. Uses Tau Ceti's Krylov stabilization API. -/
private theorem no_short {A : Matrix V V ℝ} {s : V → ℝ} {d : ℕ}
    (h : LinearIndependent ℝ (fun i : Fin d => (A ^ (i : ℕ)) *ᵥ s))
    {p : ℝ[X]} (hm : p.Monic) (hlt : p.natDegree < d) :
    aeval A p *ᵥ s ≠ 0 := by
  intro hz
  let k := p.natDegree
  have hd : p.degree = k := degree_eq_natDegree hm.ne_zero
  have low : (p - X ^ k).degree < (k : WithBot ℕ) := by
    rw [← hd] -- only the bound
    exact degree_sub_lt_left (by rw [degree_X_pow, hd]) hm.ne_zero
      (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
  have mem := Matrix.aeval_mulVec_mem_krylov (A := A) (r := s) low
  rw [map_sub, map_pow, aeval_X, sub_mulVec, hz, zero_sub, neg_mem_iff] at mem
  have he := Matrix.krylov_eq_of_krylov_succ_eq (krylov_succ_eq_iff.mpr mem)
    (le_max_right (Fintype.card V) k)
  have le := (A.linearIndependent_pow_mulVec_iff s).mp h
  have up := Submodule.finrank_mono (A.krylov_mono s (le_max_left (Fintype.card V) k))
  rw [he] at up
  exact (Nat.not_le_of_lt hlt) (le.trans (up.trans (A.finrank_krylov_le s k)))

/-- An exact certificate for one finite case. No diagonalization or factorization
is required. We evaluate the quotient by X-l on the signing twice. -/
theorem main_of_certificate [Nonempty V] (A : Matrix V V ℝ) (ha : A.IsSymm)
    (s : V → ℤˣ) (q : ℝ[X]) (hm : q.Monic) (hz : aeval A q = 0)
    (hi : LinearIndependent ℝ (fun i : Fin q.natDegree => (A ^ (i : ℕ)) *ᵥ val s)) :
    ∀ l ∈ (switched A s).charpoly.roots, MainAt (switched A s) l := by
  rw [switched_charpoly]
  intro l hl
  have hl' := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((mem_roots (Matrix.charpoly_monic A).ne_zero).mp hl)
  have hq : q.IsRoot l := by
    have h := spectrum.subset_polynomial_aeval A q ⟨l, hl', rfl⟩
    rw [hz] at h
    simpa [IsRoot] using h
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hq
  have mon := (monic_X_sub_C l).of_mul_monic_left (hp ▸ hm : ((X - C l)*p).Monic)
  have lt : p.natDegree < q.natDegree := by
    rw [hp, natDegree_mul (monic_X_sub_C l).ne_zero mon.ne_zero, natDegree_X_sub_C]
    omega
  let P := aeval A p
  have hP : P.IsSymm := by
    suffices ∀ f : ℝ[X], (aeval A f).IsSymm from this p
    intro f
    induction f using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
    | monomial n a =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
      exact (ha.pow n).smul a
  have eig : A * P = l • P := by
    rw [hp, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at hz
    exact hz
  let y := P *ᵥ val s
  apply (hits_iff_main A s l).mp
  refine ⟨P *ᵥ y, ?_, ?_⟩
  · rw [mulVec_mulVec, eig, Matrix.smul_mulVec]
  · change val s ⬝ᵥ (P *ᵥ y) ≠ 0
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq]
    exact mt dotProduct_self_eq_zero.mp (no_short hi mon lt)

end TreePilot
