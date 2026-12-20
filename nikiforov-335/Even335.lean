module

public import Foundation
public import Spectrum335
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open Classical Matrix Filter Topology Set

/-! Strict eventual ordering by signed moments.
After scaling by √q we work at t = 1/q. Repeatedly applying the mean value
argument transfers the first strict derivative comparison down to order zero. -/
noncomputable section
namespace Trees335
namespace Even

private theorem right_pos {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  have h := hg.and (hd.filter_mono nhdsWithin_le_nhds)
  obtain ⟨u,hu,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨u,hu,?_⟩
  intro t ht
  have d (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt f (g s) s := by
    rcases hs.1.eq_or_lt with e|l
    · subst s
      exact hd.self_of_nhds
    exact (sub ⟨l,hs.2.trans_lt ht.2⟩).2
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope f ht.1
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
  have b := sub (show c ∈ Ioo 0 u from ⟨hc.1, hc.2.trans ht.2⟩)
  rw [b.2.deriv, hz, sub_zero, sub_zero] at eq
  change 0 < f t
  rw [eq_div_iff ht.1.ne'] at eq
  exact eq ▸ mul_pos b.1 ht.1

private def coef : ℕ → ℝ
  | 0 => 1
  | j+1 => coef j * (1/2 - j)

private theorem coef_sign (j : ℕ) : 0 < coef (j+1) * (-1)^j := by
  induction j with
  | zero => norm_num [coef]
  | succ j ih =>
    have p : (0:ℝ) < (j:ℝ) + 1 - 1/2 := by
      have := Nat.cast_nonneg (α := ℝ) j
      linarith
    rw [coef, pow_succ, Nat.cast_add, Nat.cast_one]
    convert mul_pos ih p using 1
    ring

variable {I : Type} [Fintype I]

private def jet (x : I → ℝ) (j : ℕ) (t : ℝ) :=
  ∑ i, (coef j * x i ^ j) * (1 + x i * t) ^ ((1:ℝ)/2 - j)

private theorem jet_deriv (x : I → ℝ) (j : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (jet x j) (jet x (j+1) t) t := by
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < 1 + x i * t := by
    apply eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp)
  filter_upwards [pos] with t ht
  apply HasDerivAt.fun_sum
  intro i _
  have a := ((((hasDerivAt_id' t).const_mul (x i)).const_add 1).rpow_const
    (p := (1:ℝ)/2 - j) (.inl (ht i).ne')).const_mul (coef j * x i ^ j)
  convert a using 1
  rw [coef, pow_succ, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  ring

private theorem jet_zero (x : I → ℝ) (j : ℕ) :
    jet x j 0 = coef j * ∑ i, (x i)^j := by
  simp [jet, Finset.mul_sum]

private theorem jet_pos (x y : I → ℝ) (n : ℕ)
    (he : ∀ j < n, jet x j 0 = jet y j 0)
    (hlt : jet x n 0 < jet y n 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), jet x 0 t < jet y 0 t := by
  suffices ∀ k ≤ n, ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < jet y (n-k) t - jet x (n-k) t by
    simpa [sub_pos] using this n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have cont := (jet_deriv x n).self_of_nhds.continuousAt.eventually_lt
      (jet_deriv y n).self_of_nhds.continuousAt hlt
    simpa [sub_pos] using cont.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  | succ k ih =>
    intro hk
    have e : n-k = n-(k+1)+1 := by omega
    have pos := ih (by omega)
    rw [e] at pos
    apply right_pos (g := fun t => jet y (n-(k+1)+1) t - jet x (n-(k+1)+1) t) _ _ pos
    · simp [he (n-(k+1)) (by omega)]
    · filter_upwards [jet_deriv y (n-(k+1)), jet_deriv x (n-(k+1))] with t h₁ h₂
      exact h₁.sub h₂
private theorem scale_sqrt (x : I → ℝ) {q : ℝ} (hq : 0 < q) :
    (∑ i, Real.sqrt (q + x i)) = Real.sqrt q * jet x 0 q⁻¹ := by
  simp only [jet, coef, pow_zero, one_mul, Nat.cast_zero, sub_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hq.le]
  congr 1
  field_simp

/-- The strict signed moment criterion works for arbitrary finite spectra. -/
theorem strict_sum (x y : I → ℝ) (j : ℕ)
    (he : ∀ k < j+1, ∑ i, x i ^ k = ∑ i, y i ^ k)
    (hlt : (-1)^j * (∑ i, x i ^ (j+1)) < (-1)^j * (∑ i, y i ^ (j+1))) :
    ∀ᶠ q : ℕ in atTop, (∑ i, Real.sqrt (q + x i)) < ∑ i, Real.sqrt (q + y i) := by
  have cmp := jet_pos x y (j+1) (by
    intro k hk
    rw [jet_zero, jet_zero, he k hk]) (by
    rw [jet_zero, jet_zero]
    have e : (-1:ℝ)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
    have simp_mul (a : ℝ) :
        coef (j+1) * (-1)^j * ((-1)^j * a) = coef (j+1) * a := by
      rw [← mul_assoc, mul_assoc (coef (j+1)) ((-1:ℝ)^j) ((-1:ℝ)^j), e, mul_one]
    simpa only [simp_mul] using mul_lt_mul_of_pos_left hlt (coef_sign j))
  have lim : Tendsto (fun q : ℕ => (q:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually cmp, eventually_gt_atTop 0] with q h hq
  have pos : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [scale_sqrt x pos, scale_sqrt y pos]
  exact mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr pos)

private theorem first_diff {l r : List ℤ} (length : l.length = r.length)
    (h : List.Lex (· < ·) l r) :
    ∃ i < l.length, (∀ j < i, l[j]? = r[j]?) ∧
      ∃ a b, l[i]? = some a ∧ r[i]? = some b ∧ a < b := by
  induction h with
  | nil => simp at length
  | @rel a l b r hab =>
    exact ⟨0, by simp, by simp, a, b, rfl, rfl, hab⟩
  | cons _ ih =>
    obtain ⟨i, hi, before, a,b,ha,hb,lt⟩ := ih (by simpa using length)
    refine ⟨i+1, by simpa using hi, ?_, a,b,ha,hb,lt⟩
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact before j (by omega)

variable [DecidableEq I]

/-- The key and value also apply to integer offsets before the degree reduction. -/
def signedKey (A : Matrix I I ℤ) : List ℤ :=
  (List.range (Fintype.card I - 1)).map fun j => (-1 : ℤ)^(j+1) * (A^(j+2)).trace

def val (A : Matrix I I ℤ) (q : ℕ) : ℝ :=
  2 * (((A.map (Int.cast : ℤ → ℝ)).charpoly.roots).map
    (fun x => Real.sqrt (q + x))).sum

variable {A B : Matrix I I ℤ}

theorem first_moment (tr : A.trace = B.trace) (h : signedKey A < signedKey B) :
    ∃ j : ℕ, (∀ k < j+1, (A^k).trace = (B^k).trace) ∧
      (-1)^j * (A^(j+1)).trace < (-1)^j * (B^(j+1)).trace := by
  obtain ⟨i,hi,before,a,b,ha,hb,lt⟩ :=
    first_diff (l := signedKey A) (r := signedKey B) (by simp [signedKey]) h
  simp only [signedKey,List.length_map,List.length_range] at hi
  simp [signedKey,hi] at ha hb
  refine ⟨i+1, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 => simp
    | 1 => simp [tr]
    | j+2 =>
      have e := before j (by omega)
      simpa [signedKey,show j < Fintype.card I - 1 by omega] using e
  · rw [ha,hb]
    exact lt

private theorem as_power_sum (h : (A.map (Int.cast : ℤ → ℝ)).IsHermitian) (k : ℕ) :
    ∑ i, h.eigenvalues i ^ k = ((A^k).trace : ℝ) := by
  rw [← moment h]
  let f := Int.castRingHom ℝ
  change (f.mapMatrix A ^ k).trace = f (A^k).trace
  rw [← map_pow]
  simp [Matrix.trace, diag_apply, f]

private theorem as_value_sum (h : (A.map (Int.cast : ℤ → ℝ)).IsHermitian) (q : ℕ) :
    val A q = 2 * ∑ i, Real.sqrt (q + h.eigenvalues i) := by
  simp [val,h.roots_charpoly_eq_eigenvalues,Multiset.map_map]

/-- Generic eventual ordering before suppression of shared neighbors. -/
theorem strict_val (ha : (A.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (hb : (B.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (tr : A.trace = B.trace) (h : signedKey A < signedKey B) :
    ∀ᶠ q : ℕ in atTop, val A q < val B q := by
  obtain ⟨j, he, ht⟩ := first_moment tr h
  have eq (k : ℕ) (hk : k < j+1) :
      ∑ i, ha.eigenvalues i ^ k = ∑ i, hb.eigenvalues i ^ k := by
    rw [as_power_sum ha, as_power_sum hb, he k hk]
  have lt : (-1)^j * (∑ i, ha.eigenvalues i ^ (j+1)) <
      (-1)^j * (∑ i, hb.eigenvalues i ^ (j+1)) := by
    rw [as_power_sum ha, as_power_sum hb]
    exact_mod_cast ht
  filter_upwards [strict_sum _ _ j eq lt] with q hq
  rw [as_value_sum ha, as_value_sum hb]
  exact mul_lt_mul_of_pos_left hq (by norm_num)


theorem tie_val (ha : (A.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (hb : (B.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (tr : A.trace = B.trace) (h : signedKey A = signedKey B) (q : ℕ) :
    val A q = val B q := by
  unfold val
  rw [charpoly_of_moments ha hb]
  intro k hk
  rw [moment ha, moment hb, as_power_sum ha, as_power_sum hb]
  match k with
  | 0 => simp
  | 1 => simp [tr]
  | j+2 =>
    have e := congrArg (fun l : List ℤ => l[j]?) h
    simp [signedKey, show j < Fintype.card I - 1 by omega] at e
    rw [e]

/-- Uniform order on a finite set, even when eligibility varies with the residue. -/
theorem uniform_order (S : Set (Matrix I I ℤ)) (hS : S.Finite) :
    ∀ᶠ q : ℕ in atTop, ∀ A ∈ S, ∀ B ∈ S,
      (A.map (Int.cast : ℤ → ℝ)).IsHermitian →
      (B.map (Int.cast : ℤ → ℝ)).IsHermitian →
      A.trace = B.trace → (val A q ≤ val B q ↔ signedKey A ≤ signedKey B) := by
  apply (eventually_all_finite hS).mpr
  intro A _
  apply (eventually_all_finite hS).mpr
  intro B _
  by_cases ok : (A.map (Int.cast : ℤ → ℝ)).IsHermitian ∧
      (B.map (Int.cast : ℤ → ℝ)).IsHermitian ∧ A.trace = B.trace
  · obtain ⟨ha,hb,tr⟩ := ok
    rcases lt_trichotomy (signedKey A) (signedKey B) with lt|eq|gt
    · filter_upwards [strict_val ha hb tr lt] with q hq
      exact fun _ _ _ => iff_of_true hq.le lt.le
    · exact Eventually.of_forall fun q _ _ _ =>
        iff_of_true (tie_val ha hb tr eq q).le eq.le
    · filter_upwards [strict_val hb ha tr.symm gt] with q hq
      exact fun _ _ _ => iff_of_false hq.not_ge gt.not_ge
  · exact Eventually.of_forall fun _ ha hb tr => (ok ⟨ha,hb,tr⟩).elim

end Even

namespace Pair
variable {h t : ℕ} {P Q : Pair h}

/-- Distinct strict keys on eligible pairs are eventually ordered by value. -/
theorem strict_value (hp : P.eligible t) (hq : Q.eligible t) (lt : P.key < Q.key) :
    ∀ᶠ q : ℕ in atTop, P.value q < Q.value q := by
  apply Even.strict_val P.hermitian Q.hermitian ((trace_one hp).trans (trace_one hq).symm)
  simpa [Even.signedKey,key] using lt

instance finite (n : ℕ) : Finite (Pair n) :=
  Finite.of_injective (fun P : Pair n => (P.T,P.marks)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e)

theorem exists_retained (ht : t < h) : ∃ P : Pair h, P.retained t := by
  let := Fintype.ofFinite (Pair h)
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ (α := Fin h)) (n := t) (by simpa using ht.le)
  let P : Pair h := ⟨SimpleGraph.pathGraph h, s⟩
  have ok : P.eligible t := ⟨SimpleGraph.isTree_pathGraph.mpr (by omega),hs⟩
  let good := Finset.univ.filter (fun P : Pair h => P.eligible t)
  obtain ⟨Q,hQ,maxQ⟩ := Finset.exists_max_image good key ⟨P,by simp [good,ok]⟩
  exact ⟨Q,(Finset.mem_filter.mp hQ).2,fun R hR => maxQ R (by simp [good,hR])⟩

/-- A common threshold, independent of the eligible residue, respects all
strict comparisons and all ties between the marked pairs. -/
theorem uniform_order (h : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ P Q : Pair h, ∀ t : ℕ, P.eligible t → Q.eligible t →
      (P.value q ≤ Q.value q ↔ P.key ≤ Q.key) := by
  apply eventually_all.mpr
  intro P
  apply eventually_all.mpr
  intro Q
  by_cases both : ∃ t, P.eligible t ∧ Q.eligible t
  · obtain ⟨t,hp,hq⟩ := both
    rcases lt_trichotomy P.key Q.key with lt|eq|gt
    · filter_upwards [strict_value hp hq lt] with q hq'
      exact fun _ _ _ => iff_of_true hq'.le lt.le
    · exact Eventually.of_forall fun q _ _ _ =>
        iff_of_true (tied_value hp hq eq q).le eq.le
    · filter_upwards [strict_value hq hp gt] with q hq'
      exact fun _ _ _ => iff_of_false hq'.not_ge gt.not_ge
  · exact Eventually.of_forall fun _ t hp hq => (both ⟨t,hp,hq⟩).elim

theorem eventually_retained (h : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ t : ℕ, ∀ P : Pair h, P.eligible t →
      (P.retained t ↔ ∀ Q : Pair h, Q.eligible t → Q.value q ≤ P.value q) := by
  filter_upwards [uniform_order h] with q H
  intro t P hp
  exact ⟨fun ret Q hq => (H Q P t hq hp).mpr (ret.2 Q hq),
    fun win => ⟨hp,fun Q hq => (H Q P t hq hp).mp (win Q hq)⟩⟩

end Pair
end Trees335

namespace Trees335.Even
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- For any symmetric integer matrix with binary off-diagonal entries,
compute the second moment from the diagonal and the sum of all entries. -/
theorem second (A : Matrix I I ℤ) (symm : A.IsSymm)
    (bin : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) :
    (A^2).trace = (∑ i, (A i i)^2) + (∑ i, ∑ j, A i j) - A.trace := by
  rw [sq, Matrix.trace, Matrix.trace, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diag_apply,Matrix.mul_apply]
  have eq (j : I) : A i j * A j i = A i j + if i = j then (A i i)^2 - A i i else 0 := by
    by_cases h : i = j
    · subst j
      simp [sq]
    rw [symm.apply i j]
    rcases bin i j h with a|a <;> simp [a,h]
  simp_rw [eq, Finset.sum_add_distrib]
  simp
  ring

theorem incidence_second (A : Matrix I I ℤ) (C : Matrix I J ℤ)
    (bin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (off : ∀ i j, i ≠ j → A i j = (C * Cᵀ) i j)
    (unique : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) :
    (A^2).trace = (∑ i, (A i i)^2) +
      ∑ u, ((∑ i, C i u)^2 - ∑ i, C i u) := by
  have symm : A.IsSymm := by
    ext i j
    by_cases h : i = j
    · subst j; rfl
    rw [transpose_apply, off i j h,off j i (Ne.symm h)]
    simp [Matrix.mul_apply,mul_comm]
  have row (i : I) : ∑ j, A i j = (∑ j, (C * Cᵀ) i j) + (A i i - ∑ u, C i u) := by
    have eq (j : I) :
        A i j = (C*Cᵀ) i j + if i = j then A i i - ∑ u, C i u else 0 := by
      by_cases e : i = j
      · subst j
        have one (u : J) : C i u * C i u = C i u := by
          rcases bin i u with h|h <;> simp [h]
        simp [Matrix.mul_apply,one]
      simp [e,off i j e]
    rw [Finset.sum_congr rfl (fun j _ => eq j), Finset.sum_add_distrib]
    simp
  have tot : (∑ i, ∑ j, (C*Cᵀ) i j) = ∑ u, (∑ i, C i u)^2 := by
    have line (i : I) : ∑ j, (C*Cᵀ) i j = ∑ u, C i u * ∑ j, C j u := by
      simp only [Matrix.mul_apply,transpose_apply,Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [line]
    rw [Finset.sum_comm]
    simp only [sq, Finset.sum_mul]
  rw [second A symm unique]
  simp_rw [row]
  rw [Finset.sum_add_distrib,tot,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun i u => C i u)]
  simp [Matrix.trace]
  ring

private theorem ints (x : ℤ) : x ≤ x^2 ∧ (x = x^2 ↔ x = 0 ∨ x = 1) := by
  by_cases h : x = 0 ∨ x = 1
  · rcases h with h|h <;> simp [h]
  have lt : x < x^2 := by
    rcases (show x ≤ -1 ∨ 2 ≤ x by omega) with h|h <;> nlinarith
  exact ⟨lt.le,iff_of_false lt.ne h⟩

/-- Second moment minimization. In a cover with no internal edges the second
term of the bound is twice the excess degree, i.e. twice the hub count minus two. -/
theorem incidence_min (A : Matrix I I ℤ) (C : Matrix I J ℤ)
    (bin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (off : ∀ i j, i ≠ j → A i j = (C * Cᵀ) i j)
    (unique : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) :
    let lower := A.trace + 2 * ∑ u, ((∑ i, C i u) - 1)
    lower ≤ (A^2).trace ∧ (lower = (A^2).trace ↔
      (∀ i, A i i = 0 ∨ A i i = 1) ∧
      ∀ u, (∑ i, C i u) = 1 ∨ (∑ i, C i u) = 2) := by
  dsimp only
  rw [incidence_second A C bin off unique, Matrix.trace, Finset.mul_sum]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ints (A i i)).1)
  have b (x : ℤ) : 2*(x-1) ≤ x^2-x ∧ (2*(x-1) = x^2-x ↔ x=1 ∨ x=2) := by
    obtain ⟨lo,eq⟩ := ints (x-1)
    refine ⟨by linarith, ?_⟩
    rw [show x=1 ∨ x=2 ↔ x-1=0 ∨ x-1=1 by omega, ← eq]
    constructor <;> intro h <;> linarith
  have c := Finset.sum_le_sum (s := Finset.univ) (fun u _ => (b (∑ i, C i u)).1)
  simp only [diag_apply]
  refine ⟨add_le_add a c, ?_⟩
  have ac := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => (ints (A i i)).1)
  have cc := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun u _ => (b (∑ i, C i u)).1)
  simp only [Finset.mem_univ, forall_const, (ints _).2, (b _).2] at ac cc
  rw [← ac, ← cc]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha,hc⟩
    rw [ha,hc]
end Trees335.Even

namespace Trees335.Even
open Polynomial
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Shifting a real Hermitian matrix shifts each root with multiplicity. -/
theorem roots_shift {A : Matrix I I ℝ} (ha : A.IsHermitian) (q : ℝ) :
    (q • (1 : Matrix I I ℝ) + A).charpoly.roots =
    A.charpoly.roots.map (fun x => q + x) := by
  rw [ha.roots_charpoly_eq_eigenvalues]
  let φ := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) ha.eigenvectorUnitary
  have d : q • (1 : Matrix I I ℝ) + A = φ (diagonal (fun i => q + ha.eigenvalues i)) := by
    have h : diagonal (fun i => q + ha.eigenvalues i) =
        q • (1 : Matrix I I ℝ) + diagonal ha.eigenvalues := by
      ext i j
      by_cases e : i = j <;> simp [e]
    rw [h, map_add, map_smul, map_one]
    congr 1
    simpa [φ,Function.comp_def] using ha.spectral_theorem
  rw [d]
  unfold φ
  rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.charpoly_diagonal]
  rw [Polynomial.roots_prod]
  · simp only [roots_X_sub_C, Multiset.bind_singleton]
    simp [Multiset.map_map]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

/-- An h by n biadjacency block saturates the first 2h singular values.
Nonpositive Gram roots contribute zero to the sum. -/
theorem ky_dilation (G : SimpleGraph (I ⊕ J)) (hb : G.IsBipartite)
    (B : Matrix I J ℝ) (hd : adj G = dilation B)
    {A : Matrix I I ℤ} (ha : (A.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (q : ℕ) (hg : B * Bᵀ = (q:ℝ) • (1 : Matrix I I ℝ) + A.map (Int.cast : ℤ → ℝ)) :
    ky (2 * Fintype.card I) G = val A q := by
  let R := (B * Bᵀ).charpoly.roots
  have hp : (positives G : Multiset ℝ) = (R.filter (0 < ·)).map Real.sqrt := by
    unfold positives R
    rw [Multiset.sort_eq, hd, dilation_positive, positive_rectangular B]
  have len : (positives G).length ≤ Fintype.card I := by
    rw [← Multiset.coe_card, hp, Multiset.card_map]
    apply le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
    unfold R
    rw [hg, roots_shift ha, Multiset.card_map, ha.roots_charpoly_eq_eigenvalues]
    simp
  have hz : ((R.filter (fun x => ¬ 0 < x)).map Real.sqrt).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact Real.sqrt_eq_zero_of_nonpos (le_of_not_gt (Multiset.mem_filter.mp hy).2)
  rw [(ky_paired hb _).1, List.take_of_length_le len, ← Multiset.sum_coe, hp,
    ← (show ((R.filter (0 < ·)).map Real.sqrt).sum + ((R.filter (fun x => ¬0 < x)).map Real.sqrt).sum = ((R.filter (0 < ·)).map Real.sqrt).sum by rw [hz,add_zero]), ← Multiset.sum_add,
    ← Multiset.map_add, Multiset.filter_add_not]
  unfold R val
  rw [hg, roots_shift ha,Multiset.map_map]
  rfl

end Trees335.Even

namespace Trees335.Pair
open SimpleGraph
variable {h : ℕ} (P : Pair h)

private def incident (i : Fin h) (e : P.Edge) := e.val.1 = i ∨ e.val.2 = i
private def other (i : Fin h) (e : P.Edge) :=
  if e.val.1 = i then e.val.2 else e.val.1

private theorem incident_neighbors (i : Fin h) (f : Fin h → ℝ) :
    ∑ e : P.Edge, (if P.incident i e then f (P.other i e) else 0) =
    ∑ k ∈ P.T.neighborFinset i, f k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ => P.other i e) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨a,b⟩,lt,adj⟩ he
    have hh : a = i ∨ b = i := (Finset.mem_filter.mp he).2
    rw [mem_neighborFinset]
    rcases hh with rfl|rfl
    · simpa [other] using adj
    · simpa [other,lt.ne] using adj.symm
  · rintro ⟨⟨a,b⟩,lt,adj⟩ he ⟨⟨c,d⟩,lt',adj'⟩ hd eq
    have hh : a = i ∨ b = i := (Finset.mem_filter.mp he).2
    have hhd : c = i ∨ d = i := (Finset.mem_filter.mp hd).2
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    simp only [other] at eq
    change a < b at lt
    change c < d at lt'
    split_ifs at eq <;> omega
  · intro k hk
    rw [mem_neighborFinset] at hk
    rcases lt_or_gt_of_ne hk.ne with lt|gt
    · exact ⟨⟨(i,k),lt,hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩, by simp [other]⟩
    · exact ⟨⟨(k,i),gt,hk.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr rfl⟩, by simp [other,gt.ne]⟩

private theorem inc_product (i j : Fin h) :
    ∑ e : P.Edge, (if P.incident i e then (1:ℝ) else 0) *
      (if P.incident j e then (1:ℝ) else 0) =
      if i = j then (P.T.degree i : ℝ) else P.T.adjMatrix ℝ i j := by
  by_cases h : i = j
  · subst j
    simp only [ite_true,eq_self]
    calc
      _ = ∑ e : P.Edge, if P.incident i e then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        split <;> simp
      _ = _ := by simpa using P.incident_neighbors i (fun _ => 1)
  simp only [h,ite_false]
  have e : (∑ k ∈ P.T.neighborFinset i, if k = j then (1:ℝ) else 0) =
      P.T.adjMatrix ℝ i j := by simp [adjMatrix_apply]
  rw [← e, ← incident_neighbors]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,b⟩,lt,adj⟩ _
  simp only [incident,other]
  by_cases ea : a = i <;> by_cases eb : b = i <;> simp [ea,eb,h]

private abbrev privateCount (q : ℕ) (i : Fin h) := q + P.mark i - P.T.degree i
private abbrev outsideType (q : ℕ) := P.Edge ⊕ (Σ i : Fin h, Fin (P.privateCount q i))

private def block (q : ℕ) : Matrix (Fin h) (P.outsideType q) ℝ :=
  Matrix.of fun i e => match e with
    | .inl a => if P.incident i a then 1 else 0
    | .inr p => if p.1 = i then 1 else 0

private theorem adj_eq (q : ℕ) : adj (P.graph q) = dilation (P.block q) := by
  ext (i | (e | p)) (j | (r | s)) <;>
    rw [adj,adjMatrix_apply] <;> simp [graph,build,fromRel_adj,dilation,block,incident, Function.swap] <;> congr 1

private theorem leaf_product (q : ℕ) (i j : Fin h) :
    (∑ p : Σ k : Fin h, Fin (P.privateCount q k),
      (if p.1 = i then (1:ℝ) else 0) * (if p.1 = j then (1:ℝ) else 0)) =
    if i = j then (P.privateCount q i : ℝ) else 0 := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · by_cases h : i=j <;> simp [h]
  · intro k _ h
    simp [h]
  · simp


private theorem gram (q : ℕ) (hq : ∀ i, P.T.degree i ≤ q + P.mark i) :
    P.block q * (P.block q)ᵀ = (q:ℝ) • (1 : Matrix (Fin h) (Fin h) ℝ) +
        P.L.map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply,block,of_apply]
  rw [inc_product, leaf_product]
  by_cases e : i = j
  · subst j
    simp [privateCount, L, Nat.cast_sub (hq i), adjMatrix_apply]
  · simp [L,e,adjMatrix_apply]

/-- Every feasible constructed even graph attains its finite spectral formula. -/
theorem graph_ky (q : ℕ) (ht : (P.graph q).IsTree) (hq : ∀ i, P.T.degree i ≤ q + P.mark i) :
    ky (2*h) (P.graph q) = P.value q := by
  simpa only [Fintype.card_fin,Even.val,value] using! Even.ky_dilation (P.graph q) ht.isBipartite
    (P.block q) (P.adj_eq q) P.hermitian q (P.gram q hq)
end Trees335.Pair

namespace Trees335.Pair
open SimpleGraph
variable {h t : ℕ} {P : Pair h}

/-- The second moment lower bound is attained by every eligible marked tree. -/
theorem trace_two (hp : P.eligible t) :
    (P.L^2).trace = (t:ℤ) + 2 * (h - 1 : ℤ) := by
  have row (i : Fin h) : (P.L^2) i i = (P.mark i : ℤ) + P.T.degree i := by
    have eq (j : Fin h) :
        P.L i j * P.L j i = (if i=j then (P.mark i : ℤ) else 0) +
          (if P.T.Adj i j then 1 else 0) := by
      by_cases e : i = j
      · subst j
        simp [L,mark,adjMatrix_apply]
      by_cases a : P.T.Adj i j
      · simp [L,adjMatrix_apply,e,Ne.symm e,a,a.symm]
      · have b : ¬P.T.Adj j i := fun x => a x.symm
        simp [L,adjMatrix_apply,e,Ne.symm e,a,b]
    rw [sq, Matrix.mul_apply]
    simp_rw [eq, Finset.sum_add_distrib]
    have en : Finset.univ.filter (P.T.Adj i) = P.T.neighborFinset i := by
      ext j; simp
    simp [en]
  have total : (∑ i, (P.T.degree i : ℤ)) = 2 * (h - 1 : ℤ) := by
    have e := hp.1.card_edgeFinset
    rw [Fintype.card_fin] at e
    rw [← Nat.cast_sum, P.T.sum_degrees_eq_twice_card_edges]
    push_cast
    omega
  rw [Matrix.trace]
  simp only [diag_apply,row,Finset.sum_add_distrib,total]
  simp [mark,hp.2]
end Trees335.Pair


namespace Trees335.Even
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

theorem smaller_second {A B : Matrix I I ℤ}
    (ha : (A.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (hb : (B.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (tr : A.trace = B.trace) (small : (A^2).trace < (B^2).trace) :
    ∀ᶠ q : ℕ in atTop, val B q < val A q := by
  have eq (k : ℕ) (hk : k < 1+1) :
      ∑ i, hb.eigenvalues i ^ k = ∑ i, ha.eigenvalues i ^ k := by
    rw [as_power_sum hb, as_power_sum ha]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp [tr]
  have lt : (-1)^1 * (∑ i, hb.eigenvalues i ^ (1+1)) <
      (-1)^1 * (∑ i, ha.eigenvalues i ^ (1+1)) := by
    rw [as_power_sum hb, as_power_sum ha]
    simpa using small
  filter_upwards [strict_sum _ _ 1 eq lt] with q hq
  rw [as_value_sum ha, as_value_sum hb]
  exact mul_lt_mul_of_pos_left hq (by norm_num)

/-- For bounded offsets, competing with a single eligible marked tree forces
both structural equalities. The column type of the incidence matrix may grow. -/
theorem force_balanced {h t : ℕ} {P : Pair h} (hp : P.eligible t)
    (S : Set (Matrix (Fin h) (Fin h) ℤ)) (hS : S.Finite) :
    ∀ᶠ q : ℕ in atTop, ∀ A ∈ S,
      (A.map (Int.cast : ℤ → ℝ)).IsHermitian →
      A.trace = (t:ℤ) → P.value q ≤ val A q →
      ∀ (K : Type) [Fintype K] (C : Matrix (Fin h) K ℤ),
      (∀ i j, C i j = 0 ∨ C i j = 1) →
      (∀ i j, i ≠ j → A i j = (C*Cᵀ) i j) →
      (∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) →
      (∑ u, ((∑ i, C i u) - 1)) = (h:ℤ) - 1 →
      (∀ i, A i i = 0 ∨ A i i = 1) ∧
      ∀ u, (∑ i, C i u) = 1 ∨ (∑ i, C i u) = 2 := by
  apply (eventually_all_finite hS).mpr
  intro A _
  have strict : ∀ᶠ q : ℕ in atTop,
      (A.map (Int.cast : ℤ → ℝ)).IsHermitian →
      A.trace = (t:ℤ) → (P.L^2).trace < (A^2).trace → val A q < P.value q := by
    by_cases ok : (A.map (Int.cast : ℤ → ℝ)).IsHermitian ∧
        A.trace = (t:ℤ) ∧ (P.L^2).trace < (A^2).trace
    · obtain ⟨ha,tr,small⟩ := ok
      filter_upwards [smaller_second P.hermitian ha ((Pair.trace_one hp).trans tr.symm) small]
        with q hq
      exact fun _ _ _ => hq
    exact Eventually.of_forall fun _ ha tr small => (ok ⟨ha,tr,small⟩).elim
  filter_upwards [strict] with q cmp
  intro ha tr win K inst C bin off unique excess
  obtain ⟨lower,eq⟩ := incidence_min A C bin off unique
  apply eq.mp
  refine le_antisymm lower (le_of_not_gt ?_)
  rw [excess,tr,← Pair.trace_two hp]
  exact fun small => win.not_gt (cmp ha tr small)
end Trees335.Even

namespace Trees335.Pair

theorem incident_count {h : ℕ} (P : Pair h) (i : Fin h) :
    (∑ e : P.Edge, if e.val.1 = i ∨ e.val.2 = i then (1 : ℕ) else 0) = P.T.degree i := by
  have e := P.incident_neighbors i (fun _ => 1)
  have rep (x : P.Edge) : (if P.incident i x then (1:ℝ) else 0) =
      if x.val.1 = i ∨ x.val.2 = i then 1 else 0 := by
    unfold incident
    congr 1
  simp only [rep] at e
  simpa using e

end Trees335.Pair

namespace Trees335.Even
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem reindex_trace (A : Matrix I I ℤ) (e : I ≃ J) :
    (Matrix.reindex e e A).trace = A.trace :=
  Equiv.sum_comp e.symm (fun i => A i i)

theorem reindex_val (A : Matrix I I ℤ) (e : I ≃ J) (q : ℕ) :
    val (Matrix.reindex e e A) q = val A q := by
  unfold val
  rw [show (Matrix.reindex e e A).map (Int.cast : ℤ → ℝ) =
    Matrix.reindex e e (A.map (Int.cast : ℤ → ℝ)) from rfl, Matrix.charpoly_reindex]

theorem reindex_key (A : Matrix I I ℤ) (e : I ≃ J) :
    signedKey (Matrix.reindex e e A) = signedKey A := by
  unfold signedKey
  rw [Fintype.card_congr e.symm]
  apply List.map_congr_left
  intro j _
  change (-1:ℤ)^(j+1) * ((Matrix.reindexAlgEquiv ℤ ℤ e) A ^ (j+2)).trace = _
  rw [← map_pow]
  exact congrArg (fun a : ℤ => (-1:ℤ)^(j+1) * a) (reindex_trace _ e)

def bounded (h : ℕ) (M : ℤ) : Set (Matrix (Fin h) (Fin h) ℤ) :=
  Set.range (fun x : Fin h → Fin h → ↥(Set.Icc (-M) M) =>
    Matrix.of (fun i j => (x i j).val))

theorem bounded_finite (h : ℕ) (M : ℤ) : (bounded h M).Finite := Set.finite_range _

omit [Fintype I] in
theorem mem_bounded {h : ℕ} {M : ℤ} (hm : 1 ≤ M) (e : I ≃ Fin h) (A : Matrix I I ℤ)
    (diag : ∀ i, |A i i| ≤ M)
    (binary : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) :
    Matrix.reindex e e A ∈ bounded h M := by
  have bounds (i j : I) : A i j ∈ Set.Icc (-M) M := by
    by_cases eq : i = j
    · subst j
      exact abs_le.mp (diag i)
    rw [Set.mem_Icc]
    rcases binary i j eq with a|a <;> omega
  exact ⟨(fun i j => ⟨_,bounds (e.symm i) (e.symm j)⟩),rfl⟩



/-- One threshold works for all residues and relabelings. Only the diagonal
offsets need a separate bound. The number of nonhub vertices is unrestricted. -/
theorem bounded_selection (h : ℕ) (M : ℤ) (hm : 1 ≤ M) :
    ∀ᶠ q : ℕ in atTop, ∀ (P : Pair h), P.T.IsTree →
      ∀ (U K : Type) [Fintype U] [DecidableEq U] [Fintype K],
      Fintype.card U = h →
      ∀ (A : Matrix U U ℤ) (C : Matrix U K ℤ),
      (A.map (Int.cast : ℤ → ℝ)).IsHermitian →
      A.trace = (P.marks.card : ℤ) →
      (∀ i, |A i i| ≤ M) →
      (∀ i j, C i j = 0 ∨ C i j = 1) →
      (∀ i j, i ≠ j → A i j = (C*Cᵀ) i j) →
      (∀ i j, i ≠ j → A i j = 0 ∨ A i j = 1) →
      (∑ u, ((∑ i, C i u) - 1)) = (h:ℤ) - 1 →
      P.value q ≤ val A q →
      (∀ i, A i i = 0 ∨ A i i = 1) ∧
      ∀ u, (∑ i, C i u) = 1 ∨ (∑ i, C i u) = 2 := by
  apply eventually_all.mpr
  intro P
  by_cases ht : P.T.IsTree
  · have hp : P.eligible P.marks.card := ⟨ht,rfl⟩
    filter_upwards [force_balanced hp _ (bounded_finite h M)] with q H
    intro _ U K _ _ _ size A C herm tr diag bin off unique exc win
    let e := Fintype.equivFinOfCardEq size
    let D := C.submatrix e.symm id
    have sum (u : K) : (∑ i, D i u) = ∑ i, C i u :=
      Equiv.sum_comp e.symm (fun i => C i u)
    have w : P.value q ≤ val (Matrix.reindex e e A) q := by
      rwa [reindex_val]
    obtain ⟨offsets,cols⟩ := H _ (mem_bounded hm e A diag unique)
      (herm.submatrix e.symm) ((reindex_trace A e).trans tr) w K D
      (fun i j => bin (e.symm i) j)
      (fun i j ne => off (e.symm i) (e.symm j) (e.symm.injective.ne ne))
      (fun i j ne => unique (e.symm i) (e.symm j) (e.symm.injective.ne ne))
      (by simpa only [sum] using exc)
    refine ⟨fun i => ?_,fun u => ?_⟩
    · simpa using offsets (e i)
    · simpa only [sum] using cols u
  exact Eventually.of_forall fun _ ht' => (ht ht').elim
end Trees335.Even
