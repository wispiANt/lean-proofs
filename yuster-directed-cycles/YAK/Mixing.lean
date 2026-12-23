module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-! # Mixing on a Cayley digraph

Generalized from the module `YC4.Mixing` of the `k = 4` development: the field `GF(5^6)` and the
12 coordinates there are a finite field `F` of characteristic `p` and `r` coordinates here.
Generators are `v(a, c) = c (a, a², …, a^r)`, `a ∈ A` (any finite set of field elements), `c ∈ B`,
and `λ = p r |B|`. Only `ℓ 1 = 1` is used.

Proof outline: with `E y x = ψ(ℓ(∑ yᵢ xᵢ))`, orthogonality `∑_y E y x = n [x = 0]` gives
`n · e(P,Q) = ∑_y S_P(y) μ(y) conj S_Q(y)`; the `y = 0` term is `d|P||Q|`, `|μ(y)| ≤ p r |B|` for
`y ≠ 0`, then Cauchy–Schwarz and Parseval. -/

namespace YusterAllK

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F] {r : ℕ}

/-- `v(a, c) = c (a, a², …, a^r)`. -/
def gen (a c : F) : Fin r → F := fun k => c * a ^ (k.val + 1)

/-- `B = ℓ⁻¹(1)`. -/
noncomputable def Bset (ell : F →ₗ[ZMod p] ZMod p) : Finset F := univ.filter fun c => ell c = 1

/-- Arcs from `P` to `Q`, counted by label. -/
noncomputable def cut (ell : F →ₗ[ZMod p] ZMod p) (A : Finset F) (P Q : Finset (Fin r → F)) : ℕ :=
  #((P ×ˢ (A ×ˢ Bset ell)).filter fun z => z.1 + gen z.2.1 z.2.2 ∈ Q)

/-! ## The character `ψ` of `ZMod p` -/

/-- The standard additive character of `ZMod p`. -/
noncomputable abbrev psi (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ := ZMod.stdAddChar

lemma norm_psi (k : ZMod p) : ‖psi p k‖ = 1 := by
  simp [psi, ZMod.stdAddChar_apply]

lemma psi_eq_one {k : ZMod p} (h : psi p k = 1) : k = 0 := by
  rw [← (psi p).map_zero_eq_one] at h
  exact ZMod.injective_stdAddChar h

/-- Translation cancellation: a sum of `ψ ∘ φ` over a translation-invariant set vanishes when
`φ` is nonzero at the translation. -/
lemma sum_psi_eq_zero {G : Type*} [AddCommGroup G] (s : Finset G) (φ : G →+ ZMod p) (z : G)
    (hs : ∀ g, g + z ∈ s ↔ g ∈ s) (hz : φ z ≠ 0) : ∑ g ∈ s, psi p (φ g) = 0 := by
  have hsh : ∑ g ∈ s, psi p (φ (g + z)) = ∑ g ∈ s, psi p (φ g) :=
    Finset.sum_nbij' (· + z) (· - z) (fun g hg => (hs g).2 hg)
      (fun g hg => (hs (g - z)).1 (by simpa using hg)) (fun g _ => by simp) (fun g _ => by simp)
      (fun g _ => rfl)
  simp only [map_add, AddChar.map_add_eq_mul] at hsh
  rw [← Finset.sum_mul] at hsh
  have h1 : psi p (φ z) ≠ 1 := fun h => hz (psi_eq_one h)
  have h2 : (∑ g ∈ s, psi p (φ g)) * (psi p (φ z) - 1) = 0 := by linear_combination hsh
  rcases mul_eq_zero.1 h2 with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) h1

/-! ## The characters `E y` of `(Fin r → F)` -/

/-- `E y x = ψ(ℓ(∑ᵢ yᵢ xᵢ))`. -/
noncomputable def E (ell : F →ₗ[ZMod p] ZMod p) (y x : (Fin r → F)) : ℂ := psi p (ell (∑ i, y i * x i))

lemma E_add (ell : F →ₗ[ZMod p] ZMod p) (y x x' : (Fin r → F)) : E ell y (x + x') = E ell y x * E ell y x' := by
  simp only [E, Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add, AddChar.map_add_eq_mul]

lemma E_neg (ell : F →ₗ[ZMod p] ZMod p) (y x : (Fin r → F)) : E ell y (-x) = starRingEnd ℂ (E ell y x) := by
  simp only [E, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, map_neg, AddChar.map_neg_eq_conj]

lemma E_zero_left (ell : F →ₗ[ZMod p] ZMod p) (x : (Fin r → F)) : E ell 0 x = 1 := by
  simp [E]

/-- Orthogonality: `∑_y E y x = n [x = 0]`. -/
lemma sum_E (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (x : (Fin r → F)) :
    ∑ y, E ell y x = if x = 0 then (Fintype.card (Fin r → F) : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp [E]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi' : x i ≠ 0 := hi
    let φ : (Fin r → F) →+ ZMod p := AddMonoidHom.mk' (fun y => ell (∑ j, y j * x j)) (by
      intro a b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add])
    refine sum_psi_eq_zero Finset.univ φ (Pi.single i (x i)⁻¹) (by simp) ?_
    simp only [φ, AddMonoidHom.mk'_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
      Pi.single_eq_same, inv_mul_cancel₀ hi', h1]
    exact one_ne_zero

/-- The indicator of `Q`, expanded in characters. -/
lemma ind_eq (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (Q : Finset (Fin r → F)) (w : (Fin r → F)) :
    (if w ∈ Q then (Fintype.card (Fin r → F) : ℂ) else 0) =
      ∑ u ∈ Q, ∑ y, E ell y w * starRingEnd ℂ (E ell y u) := by
  have key : ∀ u, ∑ y, E ell y w * starRingEnd ℂ (E ell y u) =
      if w = u then (Fintype.card (Fin r → F) : ℂ) else 0 := by
    intro u
    simp_rw [← E_neg, ← E_add]
    rw [sum_E ell h1, ← sub_eq_add_neg]
    simp only [sub_eq_zero]
  simp_rw [key]
  rw [Finset.sum_ite_eq]

/-- Parseval for an indicator: `∑_y |S(y)|² = n |S|`. -/
lemma parseval (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (S : Finset (Fin r → F)) :
    ∑ y, ‖∑ x ∈ S, E ell y x‖ ^ 2 = (Fintype.card (Fin r → F) : ℝ) * S.card := by
  have key : ∀ s : ℂ, ((‖s‖ ^ 2 : ℝ) : ℂ) = s * starRingEnd ℂ s := fun s => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key, map_sum, Finset.sum_mul, Finset.mul_sum, ← E_neg, ← E_add]
  have inner : ∀ x ∈ S, ∑ x' ∈ S, ∑ y, E ell y (x + -x') = (Fintype.card (Fin r → F) : ℂ) := by
    intro x hx
    simp_rw [sum_E ell h1, ← sub_eq_add_neg]
    simp only [sub_eq_zero]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.2 (fun h => absurd hx h)]
  calc ∑ y, ∑ x ∈ S, ∑ x' ∈ S, E ell y (x + -x')
      = ∑ x ∈ S, ∑ x' ∈ S, ∑ y, E ell y (x + -x') := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r → F)))]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ S, (Fintype.card (Fin r → F) : ℂ) := Finset.sum_congr rfl inner
    _ = _ := by push_cast; rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma parseval_erase (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (S : Finset (Fin r → F)) :
    ∑ y ∈ Finset.univ.erase 0, ‖∑ x ∈ S, E ell y x‖ ^ 2 =
      (Fintype.card (Fin r → F) : ℝ) * S.card - (S.card : ℝ) ^ 2 := by
  have h := parseval ell h1 S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : (Fin r → F)))] at h
  simp only [E_zero_left, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast] at h
  linarith

/-- The counting identity `n · e(P,Q) = ∑_y S_P(y) μ(y) conj S_Q(y)`. -/
lemma main_identity (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (A : Finset F) (P Q : Finset (Fin r → F)) :
    (Fintype.card (Fin r → F) : ℂ) * (cut ell A P Q : ℂ) =
      ∑ y, (∑ x ∈ P, E ell y x) * (∑ ac ∈ A ×ˢ Bset ell, E ell y (gen ac.1 ac.2)) *
        starRingEnd ℂ (∑ u ∈ Q, E ell y u) := by
  rw [cut, Finset.natCast_card_filter, Finset.mul_sum]
  simp_rw [mul_ite, mul_one, mul_zero, ind_eq ell h1 Q]
  have step : ∀ z : (Fin r → F) × (F × F),
      ∑ u ∈ Q, ∑ y, E ell y (z.1 + gen z.2.1 z.2.2) * starRingEnd ℂ (E ell y u) =
        ∑ y, ∑ u ∈ Q, E ell y z.1 * E ell y (gen z.2.1 z.2.2) * starRingEnd ℂ (E ell y u) := by
    intro z
    rw [Finset.sum_comm (s := Q)]
    simp_rw [E_add]
  simp_rw [step]
  rw [Finset.sum_comm (s := P ×ˢ (A ×ˢ Bset ell))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum, Finset.mul_sum, Finset.sum_comm (s := P ×ˢ (A ×ˢ Bset ell))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, Finset.sum_product (s := P), Finset.sum_mul_sum]

/-! ## The eigenvalue bound `|μ(y)| ≤ (p * r)|B|` for `y ≠ 0` -/

/-- `f_y(a) = ∑ᵢ yᵢ a^(i+1)`. -/
noncomputable def fy (y : (Fin r → F)) (a : F) : F := ∑ i, y i * a ^ (i.val + 1)

lemma E_gen (ell : F →ₗ[ZMod p] ZMod p) (y : (Fin r → F)) (a c : F) :
    E ell y (gen a c) = psi p (ell (c * fy y a)) := by
  have h : (∑ i, y i * gen a c i) = c * fy y a := by
    rw [fy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [gen]; ring
  unfold E
  rw [h]

lemma exists_ker (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (z : F) (hz : z ≠ ell z • (1 : F)) :
    ∃ w, ell w = 0 ∧ ell (w * z) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ w : F, ell (w * z) = ell w * ell z := by
    intro w
    have h0 : ell (w - ell w • (1 : F)) = 0 := by
      rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
    have h2 := hcon _ h0
    rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul] at h2
    exact sub_eq_zero.1 h2
  have hu : z - ell z • (1 : F) ≠ 0 := sub_ne_zero.2 hz
  have h3 : ell ((z - ell z • (1 : F))⁻¹ * (z - ell z • (1 : F))) = 0 := by
    rw [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, key, smul_eq_mul]
    ring
  rw [inv_mul_cancel₀ hu, h1] at h3
  exact absurd h3 one_ne_zero

lemma inner_zero (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (z : F) (hz : z ≠ ell z • (1 : F)) :
    ∑ c ∈ Bset ell, psi p (ell (c * z)) = 0 := by
  obtain ⟨w, hw0, hw⟩ := exists_ker ell h1 z hz
  exact sum_psi_eq_zero (Bset ell)
    (AddMonoidHom.mk' (fun c => ell (c * z)) (fun a b => by rw [add_mul, map_add])) w
    (fun g => by simp [Bset, hw0]) hw

lemma card_good (ell : F →ₗ[ZMod p] ZMod p) (A : Finset F) (y : (Fin r → F)) (hy : y ≠ 0) :
    #(A.filter fun a => fy y a = ell (fy y a) • (1 : F)) ≤ (p * r) := by
  have hroot : ∀ k : ZMod p, #(A.filter fun a => fy y a = k • (1 : F)) ≤ r := by
    intro k
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    have hi' : y i ≠ 0 := hi
    let p : Polynomial F := ∑ j : Fin r, Polynomial.C (y j) * Polynomial.X ^ (j.val + 1) -
      Polynomial.C (k • (1 : F))
    have hc : p.coeff (i.val + 1) = y i := by
      simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C]
      rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right_iff.2 (fun h => absurd (Fin.ext (by omega)) hj)) (by simp)]
      simp
    have hp : p ≠ 0 := fun h => hi' (by rw [h, Polynomial.coeff_zero] at hc; exact hc.symm)
    have hdeg : p.natDegree ≤ r := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    refine le_trans (Polynomial.card_le_degree_of_subset_roots ?_) hdeg
    intro a ha
    rw [Finset.mem_val, Finset.mem_filter] at ha
    rw [Polynomial.mem_roots hp]
    show Polynomial.eval a p = 0
    simp only [p, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sub_eq_zero]
    exact ha.2
  calc #(A.filter fun a => fy y a = ell (fy y a) • (1 : F))
      ≤ #((Finset.univ : Finset (ZMod p)).biUnion fun k => A.filter fun a => fy y a = k • (1 : F)) := by
        apply Finset.card_le_card
        intro a ha
        rw [Finset.mem_filter] at ha
        exact Finset.mem_biUnion.2 ⟨ell (fy y a), Finset.mem_univ _, Finset.mem_filter.2 ha⟩
    _ ≤ ∑ k : ZMod p, #(A.filter fun a => fy y a = k • (1 : F)) := Finset.card_biUnion_le
    _ ≤ ∑ _k : ZMod p, r := Finset.sum_le_sum fun k _ => hroot k
    _ = (p * r) := by simp

lemma norm_M_le (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (A : Finset F) (y : (Fin r → F)) (hy : y ≠ 0) :
    ‖∑ ac ∈ A ×ˢ Bset ell, E ell y (gen ac.1 ac.2)‖ ≤ (p * r) * (Bset ell).card := by
  rw [Finset.sum_product]
  simp_rw [E_gen]
  rw [← Finset.sum_filter_of_ne (p := fun a => fy y a = ell (fy y a) • (1 : F)) ?_]
  · calc _ ≤ ∑ a ∈ A.filter (fun a => fy y a = ell (fy y a) • (1 : F)),
            ‖∑ c ∈ Bset ell, psi p (ell (c * fy y a))‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ A.filter (fun a => fy y a = ell (fy y a) • (1 : F)), ((Bset ell).card : ℝ) := by
          refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ (p * r) * (Bset ell).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have := card_good ell A y hy
          have hpr : ((#(A.filter fun a => fy y a = ell (fy y a) • (1 : F)) : ℕ) : ℝ) ≤ p * r := by
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hpr (by positivity)
  · intro a _ ha
    by_contra hne
    exact ha (inner_zero ell h1 _ hne)

/-! ## Real arithmetic -/

lemma real_step (N k d L cP cQ : ℝ) (hN : 0 < N) (hP0 : 0 ≤ cP) (hP : cP ≤ N) (_hQ0 : 0 ≤ cQ)
    (_hQ : cQ ≤ N) (h : |N * k - d * cP * cQ| ≤ L * (√(N * cP - cP ^ 2) * √(N * cQ - cQ ^ 2))) :
    |k - N * d * (cP / N) * (cQ / N)| ≤
      N * L * √((cP / N) * (1 - cP / N) * ((cQ / N) * (1 - cQ / N))) := by
  have hN' : N ≠ 0 := hN.ne'
  have e1 : k - N * d * (cP / N) * (cQ / N) = (N * k - d * cP * cQ) / N := by
    field_simp
  have e2 : (cP / N) * (1 - cP / N) * ((cQ / N) * (1 - cQ / N)) =
      ((N * cP - cP ^ 2) * (N * cQ - cQ ^ 2)) / (N ^ 2) ^ 2 := by
    field_simp
  have ha : 0 ≤ N * cP - cP ^ 2 := by nlinarith
  rw [e1, e2, abs_div, abs_of_pos hN, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul ha, div_le_iff₀ hN]
  have e3 : N * L * (√(N * cP - cP ^ 2) * √(N * cQ - cQ ^ 2) / N ^ 2) * N =
      L * (√(N * cP - cP ^ 2) * √(N * cQ - cQ ^ 2)) := by
    field_simp
  rw [e3]
  exact h

lemma real_step2 (N k d L cP cQ : ℝ) (hN : 0 < N) (hP0 : 0 ≤ cP) (hP : cP ≤ N) (hQ0 : 0 ≤ cQ)
    (hQ : cQ ≤ N) (hL : 0 ≤ L)
    (h : |k - N * d * (cP / N) * (cQ / N)| ≤
      N * L * √((cP / N) * (1 - cP / N) * ((cQ / N) * (1 - cQ / N)))) :
    k ≤ d * cP * cQ / N + N * L / 4 := by
  have hp0 : 0 ≤ cP / N := div_nonneg hP0 hN.le
  have hp1 : cP / N ≤ 1 := by rw [div_le_iff₀ hN]; linarith
  have hq0 : 0 ≤ cQ / N := div_nonneg hQ0 hN.le
  have hq1 : cQ / N ≤ 1 := by rw [div_le_iff₀ hN]; linarith
  have hx : (cP / N) * (1 - cP / N) * ((cQ / N) * (1 - cQ / N)) ≤ (1 / 4) ^ 2 := by
    have a1 : (cP / N) * (1 - cP / N) ≤ 1 / 4 := by nlinarith [sq_nonneg (cP / N - 1 / 2)]
    have a2 : (cQ / N) * (1 - cQ / N) ≤ 1 / 4 := by nlinarith [sq_nonneg (cQ / N - 1 / 2)]
    have b2 : 0 ≤ (cQ / N) * (1 - cQ / N) := mul_nonneg hq0 (by linarith)
    nlinarith [mul_le_mul a1 a2 b2 (by norm_num)]
  have hs : √((cP / N) * (1 - cP / N) * ((cQ / N) * (1 - cQ / N))) ≤ 1 / 4 :=
    (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (by norm_num))
  have e : N * d * (cP / N) * (cQ / N) = d * cP * cQ / N := by
    field_simp
  have h2 := (abs_le.1 h).2
  rw [e] at h2
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hN.le hL)]

/-! ## The lemmas -/

/-- The centred bound `|e_J(P,Q) - n d u v| ≤ n λ √(u(1-u) v(1-v))`, where `u = |P|/n`, `v = |Q|/n`, `d = |A||B|` and `λ = p r |B|`. -/
theorem mixing_centred (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (A : Finset F) (P Q : Finset (Fin r → F)) :
    |(cut ell A P Q : ℝ) - Fintype.card (Fin r → F) * (A.card * (Bset ell).card) *
        (P.card / Fintype.card (Fin r → F)) * (Q.card / Fintype.card (Fin r → F))| ≤
      Fintype.card (Fin r → F) * ((p * r) * (Bset ell).card) *
        Real.sqrt ((P.card / Fintype.card (Fin r → F)) * (1 - P.card / Fintype.card (Fin r → F)) *
          ((Q.card / Fintype.card (Fin r → F)) * (1 - Q.card / Fintype.card (Fin r → F)))) := by
  have hn : (0 : ℝ) < Fintype.card (Fin r → F) := by exact_mod_cast Fintype.card_pos
  have hPn : (P.card : ℝ) ≤ Fintype.card (Fin r → F) := by exact_mod_cast Finset.card_le_univ P
  have hQn : (Q.card : ℝ) ≤ Fintype.card (Fin r → F) := by exact_mod_cast Finset.card_le_univ Q
  refine real_step _ _ _ _ _ _ hn (by positivity) hPn (by positivity) hQn ?_
  rw [← parseval_erase ell h1 P, ← parseval_erase ell h1 Q]
  have hid := main_identity ell h1 A P Q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : (Fin r → F)))] at hid
  simp only [E_zero_left, Finset.sum_const, nsmul_eq_mul, mul_one, map_natCast,
    Finset.card_product, Nat.cast_mul] at hid
  have hc : (((Fintype.card (Fin r → F) : ℝ) * (cut ell A P Q : ℝ) -
      (A.card : ℝ) * (Bset ell).card * P.card * Q.card : ℝ) : ℂ) =
      ∑ y ∈ Finset.univ.erase 0, (∑ x ∈ P, E ell y x) *
        (∑ ac ∈ A ×ˢ Bset ell, E ell y (gen ac.1 ac.2)) * starRingEnd ℂ (∑ u ∈ Q, E ell y u) := by
    push_cast
    linear_combination hid
  calc |(Fintype.card (Fin r → F) : ℝ) * (cut ell A P Q : ℝ) - (A.card : ℝ) * (Bset ell).card * P.card * Q.card|
      = ‖∑ y ∈ Finset.univ.erase 0, (∑ x ∈ P, E ell y x) *
        (∑ ac ∈ A ×ˢ Bset ell, E ell y (gen ac.1 ac.2)) * starRingEnd ℂ (∑ u ∈ Q, E ell y u)‖ := by
        rw [← hc, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ y ∈ Finset.univ.erase 0, ‖(∑ x ∈ P, E ell y x) *
        (∑ ac ∈ A ×ˢ Bset ell, E ell y (gen ac.1 ac.2)) * starRingEnd ℂ (∑ u ∈ Q, E ell y u)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ y ∈ Finset.univ.erase 0, (p * r) * ((Bset ell).card : ℝ) *
        (‖∑ x ∈ P, E ell y x‖ * ‖∑ u ∈ Q, E ell y u‖) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hM := norm_M_le ell h1 A y (Finset.ne_of_mem_erase hy)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        nlinarith [mul_le_mul_of_nonneg_right hM
          (mul_nonneg (norm_nonneg (∑ x ∈ P, E ell y x)) (norm_nonneg (∑ u ∈ Q, E ell y u)))]
    _ = (p * r) * ((Bset ell).card : ℝ) * ∑ y ∈ Finset.univ.erase 0,
        ‖∑ x ∈ P, E ell y x‖ * ‖∑ u ∈ Q, E ell y u‖ := by rw [Finset.mul_sum]
    _ ≤ (p * r) * ((Bset ell).card : ℝ) *
        (√(∑ y ∈ Finset.univ.erase 0, ‖∑ x ∈ P, E ell y x‖ ^ 2) *
          √(∑ y ∈ Finset.univ.erase 0, ‖∑ u ∈ Q, E ell y u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)

/-- The form used later, using u(1-u) v(1-v) ≤ 1/16 for the densities u = |P|/n and v = |Q|/n. -/
theorem mixing (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1)  (A : Finset F)
    (P Q : Finset (Fin r → F)) :
    (cut ell A P Q : ℝ) ≤ (A.card * (Bset ell).card : ℝ) * P.card * Q.card /
      Fintype.card (Fin r → F) + Fintype.card (Fin r → F) * ((p * r) * (Bset ell).card : ℝ) / 4 := by
  have hn : (0 : ℝ) < Fintype.card (Fin r → F) := by exact_mod_cast Fintype.card_pos
  have hPn : (P.card : ℝ) ≤ Fintype.card (Fin r → F) := by exact_mod_cast Finset.card_le_univ P
  have hQn : (Q.card : ℝ) ≤ Fintype.card (Fin r → F) := by exact_mod_cast Finset.card_le_univ Q
  exact real_step2 _ _ _ _ _ _ hn (by positivity) hPn (by positivity) hQn (by positivity)
    (mixing_centred ell h1 A P Q)

end YusterAllK
