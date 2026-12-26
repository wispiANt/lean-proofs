module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

@[expose] public section

/-!
# Traces of powers of a real matrix with positive semidefinite symmetric part

For a real matrix with trace `1`, nonnegative trace of the square and `u · W u ≥ 0`, and for
`m ≥ 7` not divisible by four, `tr W ^ m ≤ (tr W ^ 3 + 19) / 20`.
-/

namespace SavchenkoEight
open Finset Matrix Module

variable {n : ℕ}

/-- The trace of a power through the eigenvalues with their algebraic multiplicities. -/
theorem end_trace {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : End ℂ V) : ∃ (s : Finset ℂ) (d : ℂ → ℕ), (∀ μ, μ ∈ s ↔ f.HasEigenvalue μ) ∧
      (∀ μ ∈ s, 1 ≤ d μ) ∧ ∀ k : ℕ, LinearMap.trace ℂ V (f ^ k) = ∑ μ ∈ s, (d μ : ℂ) * μ ^ k := by
  classical
  let N := f.maxGenEigenspace
  have ind : iSupIndep N := f.independent_maxGenEigenspace
  have int : DirectSum.IsInternal N :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind
      (End.iSup_maxGenEigenspace_eq_top f)
  have fin : {μ | N μ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep ind
  refine ⟨fin.toFinset, fun μ => finrank ℂ (N μ), fun μ => ?_, fun μ hμ => ?_, fun k => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)
  · rw [Set.Finite.mem_toFinset] at hμ
    have : Nontrivial (N μ) := Submodule.nontrivial_iff_ne_bot.mpr hμ
    exact finrank_pos
  · have mp : ∀ (j : ℕ) (μ : ℂ), Set.MapsTo (f ^ j) (N μ) (N μ) := fun j μ =>
      End.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl f) j) μ
    rw [LinearMap.trace_eq_sum_trace_restrict' int fin (mp k)]
    refine sum_congr rfl fun μ _ => ?_
    have m1 : Set.MapsTo f (N μ) (N μ) := End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
    have nil := End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ
    set g : End ℂ (N μ) := f.restrict m1 with hg
    have nil' : IsNilpotent (g - algebraMap ℂ (End ℂ (N μ)) μ) := by
      have e : g - algebraMap ℂ (End ℂ (N μ)) μ = (f - algebraMap ℂ (End ℂ V) μ).restrict
          (End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ) := by
        ext x; rfl
      rw [e]; exact nil
    have pw : ∀ j, (f ^ j).restrict (mp j μ) = g ^ j := by
      intro j; exact (End.pow_restrict (f' := f) (p := N μ) j m1 (mp j μ)).symm
    rw [pw]
    induction k with
    | zero => simp
    | succ k ih =>
      have := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := g ^ k) (g := g) μ
        (Commute.pow_left (Commute.refl g) k) nil'
      rw [pow_succ, End.mul_eq_comp, this, ih]; ring

/-- The eigenvalue data of a real matrix with positive semidefinite symmetric part. -/
theorem eig_data (W : Matrix (Fin n) (Fin n) ℝ)
    (psd : ∀ u : Fin n → ℝ, 0 ≤ ∑ i, u i * (W *ᵥ u) i) :
    ∃ (s : Finset ℂ) (d : ℂ → ℕ), (∀ μ ∈ s, 1 ≤ d μ ∧ 0 ≤ μ.re ∧ (starRingEnd ℂ) μ ∈ s) ∧
      ∀ k : ℕ, (W ^ k).trace = ∑ μ ∈ s, (d μ : ℝ) * (μ ^ k).re := by
  set Wc : Matrix (Fin n) (Fin n) ℂ := W.map Complex.ofRealHom with hWc
  obtain ⟨s, d, hs, hd, ht⟩ := end_trace (Matrix.toLin' Wc)
  have ev : ∀ μ, End.HasEigenvalue (Matrix.toLin' Wc) μ → ∃ v : Fin n → ℂ, v ≠ 0 ∧ Wc *ᵥ v = μ • v := by
    intro μ h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  refine ⟨s, d, fun μ hμ => ⟨hd μ hμ, ?_, ?_⟩, fun k => ?_⟩
  · obtain ⟨v, v0, hv⟩ := ev μ ((hs μ).mp hμ)
    have e : ∀ i, ∑ j, (W i j : ℂ) * v j = μ * v i := by
      intro i; have := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, hWc] using this
    have re : ∀ i, (W *ᵥ fun j => (v j).re) i = μ.re * (v i).re - μ.im * (v i).im := by
      intro i; have := congrArg Complex.re (e i)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using this
    have im : ∀ i, (W *ᵥ fun j => (v j).im) i = μ.re * (v i).im + μ.im * (v i).re := by
      intro i; have := congrArg Complex.im (e i)
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using this
    have p1 := psd fun j => (v j).re
    have p2 := psd fun j => (v j).im
    simp only [re, im] at p1 p2
    have tot : 0 ≤ μ.re * ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
      have := add_nonneg p1 p2
      rw [← sum_add_distrib] at this
      rw [mul_sum]
      convert this using 1
      exact sum_congr rfl fun i _ => by ring
    have pos : 0 < ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp v0
      refine sum_pos' (fun i _ => by positivity) ⟨i, mem_univ i, ?_⟩
      by_contra hc
      apply hi
      have a : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
      have b : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
      exact Complex.ext a b
    by_contra hc
    push Not at hc
    nlinarith
  · obtain ⟨v, v0, hv⟩ := ev μ ((hs μ).mp hμ)
    rw [hs]
    refine End.hasEigenvalue_of_hasEigenvector (x := fun i => (starRingEnd ℂ) (v i))
      ⟨End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · ext i
      have := congrArg (starRingEnd ℂ) (congrFun hv i)
      simpa [Matrix.mulVec, dotProduct, hWc] using this
    · intro h; apply v0; ext i
      have := congrFun h i
      simpa using this
  · have a := ht k
    have b : (Matrix.toLin' Wc) ^ k = Matrix.toLin' (Wc ^ k) := by
      have := map_pow (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) Wc k
      exact this.symm
    rw [b, Matrix.trace_toLin'_eq, hWc, ← Matrix.map_pow] at a
    have c := congrArg Complex.re a
    have e : ((W ^ k).map Complex.ofRealHom).trace = ((W ^ k).trace : ℂ) := by
      simp [Matrix.trace]
    rw [e, Complex.ofReal_re, Complex.re_sum] at c
    rw [c]
    refine sum_congr rfl fun μ _ => ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]

/-- `m ≤ (7 / 8) 2 ^ ((m - 1) / 2)`. -/
theorem num_bound (m : ℕ) (h7 : 7 ≤ m) (h4 : ¬ 4 ∣ m) :
    8 * m ≤ 7 * 2 ^ ((m - 1) / 2) := by
  have key : ∀ h : ℕ, 4 ≤ h → 8 * (2 * h + 2) ≤ 7 * 2 ^ h := by
    intro h hh
    induction h, hh using Nat.le_induction with
    | base => norm_num
    | succ h hh ih => rw [pow_succ]; omega
  rcases Nat.lt_or_ge m 9 with g | g
  · have : m = 7 := by omega
    subst this; norm_num
  · have := key ((m - 1) / 2) (by omega)
    omega

theorem re_pow_le {z : ℂ} (hr : 0 ≤ z.re) (hz : z.re ^ 2 + z.im ^ 2 ≤ 1 / 2) (m : ℕ) (h7 : 7 ≤ m)
    (h4 : ¬ 4 ∣ m) : (z ^ m).re ≤ 7 / 8 * z.re := by
  set w : ℂ := z.im * Complex.I with hw
  have zw : z - w = z.re := by
    apply Complex.ext <;> simp [hw]
  set ρ := ‖z‖ with hρ
  have ρ2 : ρ ^ 2 ≤ 1 / 2 := by rw [hρ, Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have ρ0 : 0 ≤ ρ := norm_nonneg _
  have ρ1 : ρ ≤ 1 := by nlinarith
  have wn : ‖w‖ ≤ ρ := by
    rw [hw, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact Complex.abs_im_le_norm z
  have diff : ∀ j : ℕ, ‖z ^ (j + 1) - w ^ (j + 1)‖ ≤ (j + 1) * z.re * ρ ^ j := by
    intro j
    induction j with
    | zero => simp [zw, abs_of_nonneg hr]
    | succ j ih =>
      have e : z ^ (j + 1 + 1) - w ^ (j + 1 + 1) =
          z * (z ^ (j + 1) - w ^ (j + 1)) + (z - w) * w ^ (j + 1) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, zw, Complex.norm_real, Real.norm_of_nonneg hr, norm_pow]
      have a : ‖z‖ * ‖z ^ (j + 1) - w ^ (j + 1)‖ ≤ ρ * ((j + 1) * z.re * ρ ^ j) := by gcongr
      have b : z.re * ‖w‖ ^ (j + 1) ≤ z.re * ρ ^ (j + 1) := by gcongr
      push_cast
      calc _ ≤ ρ * ((j + 1) * z.re * ρ ^ j) + z.re * ρ ^ (j + 1) := add_le_add a b
        _ = _ := by ring
  have wre : (w ^ m).re ≤ 0 := by
    have : w ^ m = (z.im ^ m : ℝ) * Complex.I ^ m := by rw [hw, mul_pow]; push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have ko : Odd k := by
        rw [← Nat.not_even_iff_odd]; rintro ⟨j, rfl⟩; exact h4 ⟨j, by ring⟩
      rw [pow_mul Complex.I, Complex.I_sq, ko.neg_one_pow, pow_mul]
      have : 0 ≤ (z.im ^ 2) ^ k := by positivity
      simp; exact this
    · have : (Complex.I ^ (2 * k + 1)).re = 0 := by
        rw [pow_succ, pow_mul, Complex.I_sq]
        rcases neg_one_pow_eq_or ℂ k with h | h <;> simp [h]
      rw [this, mul_zero]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have a := (Complex.re_le_norm _).trans (diff j)
  rw [Complex.sub_re] at a
  have pw : ρ ^ j ≤ (1 / 2) ^ (j / 2) := by
    calc ρ ^ j ≤ ρ ^ (2 * (j / 2)) := pow_le_pow_of_le_one ρ0 ρ1 (by omega)
      _ = (ρ ^ 2) ^ (j / 2) := pow_mul _ _ _
      _ ≤ _ := by gcongr
  have nb := num_bound (j + 1) h7 h4
  rw [Nat.add_sub_cancel] at nb
  have nb' : 8 * ((j : ℝ) + 1) ≤ 7 * 2 ^ (j / 2) := by exact_mod_cast nb
  have fin : ((j : ℝ) + 1) * ρ ^ j ≤ 7 / 8 := by
    calc ((j : ℝ) + 1) * ρ ^ j ≤ (7 / 8 * 2 ^ (j / 2)) * (1 / 2) ^ (j / 2) := by
          apply mul_le_mul _ pw (by positivity) (by positivity); linarith
      _ = 7 / 8 := by rw [mul_assoc, ← mul_pow]; norm_num
  nlinarith

/-- **Trace inequality.** -/
theorem trace_ineq (W : Matrix (Fin n) (Fin n) ℝ)
    (psd : ∀ u : Fin n → ℝ, 0 ≤ ∑ i, u i * (W *ᵥ u) i) (t1 : W.trace = 1)
    (t2 : 0 ≤ (W ^ 2).trace) (m : ℕ) (h7 : 7 ≤ m) (h4 : ¬ 4 ∣ m) :
    (W ^ m).trace ≤ 1 / 20 * (W ^ 3).trace + 19 / 20 := by
  obtain ⟨s, d, hs, ht⟩ := eig_data W psd
  have s1 : ∑ μ ∈ s, (d μ : ℝ) * μ.re = 1 := by
    have := ht 1; simp only [pow_one, t1] at this; exact this.symm
  have s2 : ∑ μ ∈ s, (d μ : ℝ) * μ.im ^ 2 ≤ ∑ μ ∈ s, (d μ : ℝ) * μ.re ^ 2 := by
    have := ht 2
    rw [this] at t2
    have e : ∀ μ : ℂ, (μ ^ 2).re = μ.re ^ 2 - μ.im ^ 2 := by
      intro μ; rw [pow_two, Complex.mul_re]; ring
    simp only [e, mul_sub, sum_sub_distrib] at t2
    linarith
  have dn : ∀ μ, (0 : ℝ) ≤ d μ := fun μ => Nat.cast_nonneg _
  have nn : ∀ μ ∈ s, 0 ≤ (d μ : ℝ) * μ.re := fun μ hμ => mul_nonneg (dn μ) (hs μ hμ).2.1
  have pt : ∀ μ ∈ s, (μ ^ m).re ≤ 1 / 20 * (μ ^ 3).re + 19 / 20 * μ.re := by
    intro μ hμ
    obtain ⟨d1, r0, cs⟩ := hs μ hμ
    have d1' : (1 : ℝ) ≤ d μ := by exact_mod_cast d1
    have cube : (μ ^ 3).re = μ.re ^ 3 - 3 * μ.re * μ.im ^ 2 := by
      rw [show μ ^ 3 = μ * μ * μ by ring]; simp only [Complex.mul_re, Complex.mul_im]; ring
    by_cases hi : μ.im = 0
    · have r1 : μ.re ≤ 1 := by
        have := single_le_sum (f := fun μ => (d μ : ℝ) * μ.re) nn hμ
        rw [s1] at this
        nlinarith
      have e : μ = (μ.re : ℂ) := Complex.ext rfl (by simpa using hi)
      have pm : (μ ^ m).re = μ.re ^ m := by
        conv_lhs => rw [e]
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [cube, pm, hi]
      have a : μ.re ^ m ≤ μ.re ^ 3 := pow_le_pow_of_le_one r0 r1 (by omega)
      have b : μ.re ^ m ≤ μ.re ^ 1 := pow_le_pow_of_le_one r0 r1 (by omega)
      rw [pow_one] at b
      nlinarith
    · set ν := (starRingEnd ℂ) μ with hν
      have ne : ν ≠ μ := by
        intro h; exact hi (Complex.conj_eq_iff_im.mp h)
      have νr : ν.re = μ.re := by simp [hν]
      have νi : ν.im ^ 2 = μ.im ^ 2 := by simp [hν]
      obtain ⟨e1, -, -⟩ := hs ν cs
      have e1' : (1 : ℝ) ≤ d ν := by exact_mod_cast e1
      have νs : ν ∈ s.erase μ := mem_erase.mpr ⟨ne, cs⟩
      set R := (s.erase μ).erase ν with hR
      have spl : ∀ f : ℂ → ℝ, ∑ x ∈ s, f x = f μ + (f ν + ∑ x ∈ R, f x) := by
        intro f; rw [← add_sum_erase s f hμ, ← add_sum_erase _ f νs]
      have Rs : ∀ x ∈ R, x ∈ s := fun x hx => mem_of_mem_erase (mem_of_mem_erase hx)
      set q : ℝ := d μ + d ν with hq
      have S1 : q * μ.re + ∑ x ∈ R, (d x : ℝ) * x.re = 1 := by
        rw [← s1, spl, νr]; ring
      have Rn : ∀ x ∈ R, 0 ≤ (d x : ℝ) * x.re := fun x hx => nn x (Rs x hx)
      have R0 := sum_nonneg Rn
      have S2 : ∑ x ∈ R, (d x : ℝ) * x.re ^ 2 ≤ (1 - 2 * μ.re) * ∑ x ∈ R, (d x : ℝ) * x.re := by
        rw [mul_sum]
        refine sum_le_sum fun x hx => ?_
        have a := single_le_sum Rn hx
        have b := (hs x (Rs x hx)).2.1
        have c : (1 : ℝ) ≤ d x := by exact_mod_cast (hs x (Rs x hx)).1
        have xle : x.re ≤ 1 - 2 * μ.re := by
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left xle (Rn x hx)]
      have im2 : 2 * μ.im ^ 2 ≤ q * μ.re ^ 2 + (1 - 2 * μ.re) * (1 - q * μ.re) := by
        have a : 2 * μ.im ^ 2 ≤ ∑ μ ∈ s, (d μ : ℝ) * μ.im ^ 2 := by
          rw [spl, νi]
          have : 0 ≤ ∑ x ∈ R, (d x : ℝ) * x.im ^ 2 :=
            sum_nonneg fun x _ => mul_nonneg (dn x) (sq_nonneg _)
          nlinarith [sq_nonneg μ.im]
        refine (a.trans s2).trans ?_
        rw [spl, νr]
        have : ∑ x ∈ R, (d x : ℝ) * x.re = 1 - q * μ.re := by linarith
        rw [this] at S2
        linarith
      have q2 : 2 ≤ q := by linarith
      have qr : q * μ.re ≤ 1 := by linarith
      have hz : μ.re ^ 2 + μ.im ^ 2 ≤ 1 / 2 := by
        have key : μ.re * ((2 + 3 * q) * μ.re - (q + 2)) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos r0
          have : q * ((2 + 3 * q) * μ.re) ≤ q * (q + 2) := by nlinarith
          have := le_of_mul_le_mul_left this (by linarith)
          linarith
        nlinarith
      have a := re_pow_le r0 hz m h7 h4
      rw [cube]
      have i2 : μ.im ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg μ.re]
      have r3 : 0 ≤ μ.re ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left i2 r0]
  rw [ht m, ht 3]
  calc ∑ μ ∈ s, (d μ : ℝ) * (μ ^ m).re
      ≤ ∑ μ ∈ s, (d μ : ℝ) * (1 / 20 * (μ ^ 3).re + 19 / 20 * μ.re) :=
        sum_le_sum fun μ hμ => mul_le_mul_of_nonneg_left (pt μ hμ) (dn μ)
    _ = 1 / 20 * ∑ μ ∈ s, (d μ : ℝ) * (μ ^ 3).re + 19 / 20 * ∑ μ ∈ s, (d μ : ℝ) * μ.re := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun μ _ => by ring
    _ = _ := by rw [s1]; ring

end SavchenkoEight
