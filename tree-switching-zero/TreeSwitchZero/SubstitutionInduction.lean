module

public import TreeSwitchZero.SubstitutionRelations

@[expose] public section


/-!
# Deletion–contraction induction for equation (10)

The coefficient predicate represents the homogeneity and directional
degree bounds (11). The hypotheses below concern only the linear forms,
the choice of a projection, and transport of that predicate. They do not
assume independence of any family of substituted polynomials.
-/

namespace TreeSwitchZero.Substitution

open MvPolynomial
variable {ι K P : Type} [DecidableEq ι] [Field K] [CommRing P]

/-- Data sufficient for deletion and contraction on the admissible
coefficients. A nonspanning deletion or a contraction leaving a zero form
can terminate at the trivial predicate. -/
inductive Regular (K : Type) [Field K] [Algebra K P] :
    Finset ι → (ι → P) → P → (P → Prop) → Prop
  | empty (a : ι → P) (q : P) (U : P → Prop) : Regular K ∅ a q U
  | trivial {s a q U} (ht : ∀ x, U x → x = 0) : Regular K s a q U
  | step {s : Finset ι} {a : ι → P} {q : P} {U D B : P → Prop}
      {h : ι} (hh : h ∈ s) (ha : a h ≠ 0)
      (z : ι → K) (hz : z ∈ relations K s a q) (hne : z h ≠ 0)
      (r : P →ₐ[K] P) (hr : r (a h) = 0) (ker : ∀ x, r x = 0 → a h ∣ x)
      (c : ι → K) (b : K)
      (ra : ∀ i ∈ s.erase h, r (a i) = a i - c i • a h)
      (rq : r q = q - b • a h)
      (u0 : U 0) (del : ∀ x, U (a h * x) → D x)
      (res : ∀ x, U x → B (r x))
      (left : Regular K (s.erase h) a q D)
      (right : Regular K (s.erase h) (r ∘ a) (r q) B) :
      Regular K s a q U

/-- Active parameters are confined to the surviving labels. -/
def Allowed (s : Finset ι) (U : P → Prop) (d : ι →₀ ℕ) (x : P) : Prop :=
  U x ∧ (x ≠ 0 → ∀ i, d i ≠ 0 → i ∈ s)

variable {s : Finset ι} {U : P → Prop} {h : ι} {G : MvPolynomial ι P}

lemma erase_allowed (hu : U 0) (hg : ∀ d, Allowed s U d (G.coeff d)) (d : ι →₀ ℕ) :
    Allowed (s.erase h) U d ((zeroAt h G).coeff d) := by
  rw [coeff_zeroAt]
  by_cases e : d h = 0
  · rw [ite_eq_left e]
    refine ⟨(hg d).1, fun hx i hi => Finset.mem_erase.mpr ⟨?_, (hg d).2 hx i hi⟩⟩
    rintro rfl
    exact hi e
  rw [ite_eq_right e]
  exact ⟨hu, fun hn => False.elim (hn rfl)⟩

variable [Infinite K] [Algebra K P] [IsDomain P] {a : ι → P} {q : P}

/-- A critical identity with coefficients admissible through the two
smaller arrangements vanishes coefficientwise. -/
theorem injective (reg : Regular K s a q U)
    (hg : ∀ d, Allowed s U d (G.coeff d)) (hv : Vanishes a (relations K s a q) G) :
    G = 0 := by
  induction reg generalizing G with
  | empty a q U =>
    have he : G = C (G.coeff 0) := by
      ext d
      rw [coeff_C]
      split
      · subst d; rfl
      rename_i hd
      by_contra hn
      apply hd
      ext i
      change 0 = d i
      by_contra hi
      exact Finset.notMem_empty i ((hg d).2 hn i (Ne.symm hi))
    have ht := hv 0 (Submodule.zero_mem _)
    rw [he, eval_C] at ht
    exact he.trans (by rw [ht, map_zero])
  | trivial ht => exact MvPolynomial.eq_zero_iff.mpr fun d => ht _ (hg d).1
  | @step s a q U D B h hh ha z hz hne r hr ker c b ra rq u0 del res left right ihD ihB =>
    by_contra hn
    have shift : ∀ d x, Allowed s U (Finsupp.single h 1 + d) x → Allowed s U d x := by
      rintro d x ⟨hx, hx'⟩
      refine ⟨hx, fun ne i hi => hx' ne i ?_⟩
      rw [Finsupp.add_apply]
      omega
    obtain ⟨H, hvH, hgH, hfree⟩ := normalize ha hz hne (Allowed s U) shift hg hn hv
    have he := erase_allowed (h := h) u0 hgH
    have hcon := contract_relations hh hvH r hr c b ra rq
    have hc := ihB (G := MvPolynomial.map r.toRingHom (zeroAt h H)) (by
      intro d
      rw [coeff_map]
      refine ⟨res _ (he d).1, fun ne => (he d).2 ?_⟩
      intro e
      exact ne (by rw [e, map_zero])) hcon
    obtain ⟨Q, eq, hvQ⟩ := quotient ha (delete_relations hh hvH) r ker hc
    have hQ := ihD (G := Q) (by
      intro d
      have hd := he d
      rw [eq, coeff_C_mul] at hd
      exact ⟨del _ hd.1, fun ne => hd.2 (mul_ne_zero ha ne)⟩) hvQ
    exact zeroAt_ne_zero hfree (by rw [eq, hQ, mul_zero])

end TreeSwitchZero.Substitution
