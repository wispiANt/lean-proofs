module

public import FixedProof.Close.Prob
public import FixedProof.Close.LogSum
public import FixedProof.Close.Shift

@[expose] public section

/-!
# Theorem 16: from the Gaussian half space to a linear threshold on `d`-sets
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LastClose

open HalfBound (Phi Phi_zero)

variable {r : ℕ}

/-- the threshold family `{X : |X| = d, ∑_{i ∈ X} a_i ≥ 0}` -/
noncomputable def thr {n : ℕ} (d : ℕ) (a : Fin n → ℝ) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X.card = d ∧ 0 ≤ ∑ i ∈ X, a i

lemma thr_sized {n : ℕ} (d : ℕ) (a : Fin n → ℝ) : Last.Sized d (thr d a) := fun _ hX => (mem_filter.1 hX).2.1

/-- on a good event the linear form of `X` is close to the Gaussian one -/
lemma abel_close (x : Last.Data r) {e : ℕ → ℝ} {a : Eucl x.n} (hm : Monotone fun i => a i) (h0 : ∑ i, a i = 0)
    {ω : Finset (Fin x.n) × Eucl x.n} (hb : ω ∉ bad x e) (hc : ω.1.card = x.d) :
    |∑ i ∈ ω.1, a i - sig x * ⟪a, ω.2⟫| ≤
      ∑ j ∈ Ico 1 x.n, (extF (fun i => a i) j - extF (fun i => a i) (j - 1)) * e j := by
  have h1 := abel_sum_ind (fun i => a i) h0 ω.1 hc
  have h2 : ⟪a, ω.2⟫ = _ := abel_sum_gauss (fun i => a i) h0 ω.2
  rw [h1, h2, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hj1, hjn⟩ := mem_Ico.1 hj
  have hd : 0 ≤ extF (fun i => a i) j - extF (fun i => a i) (j - 1) := by
    rw [extF_of_lt _ hjn, extF_of_lt _ (by omega : j - 1 < x.n), sub_nonneg]
    exact hm (Fin.mk_le_mk.2 (Nat.sub_le j 1))
  have h3 := mul_le_mul_of_nonneg_left (not_bad hb hjn.le) hd
  rw [← abs_of_nonneg hd, ← abs_mul, abs_of_nonneg hd] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [← abs_neg]; congr 1
  rw [show x.p = (x.d : ℝ) / x.n from rfl]; ring

/-- the sum of errors along `a` -/
lemma errF_sum_le (n : ℕ) (hn : 0 < n) {C s : ℝ} (hC : 0 < C) (hs : 0 ≤ s) (a : Fin n → ℝ) (hm : Monotone a)
    (h0 : ∑ i, a i = 0) (h1 : ∑ i, a i ^ 2 = 1) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ha : ∀ i, |a i| ≤ τ) :
    ∑ j ∈ Ico 1 n, (extF a j - extF a (j - 1)) * errF n C s j ≤ C * τ * (2 * s + 24 + 12 * Real.log (1 / τ)) := by
  have h2 := sum_diff_log_le a hm h0 h1 hτ hτ1 ha
  have h3 := sum_extF_diff a hn
  have h4 := (abs_le.1 (ha ⟨n - 1, by omega⟩)).2
  have h5 := (abs_le.1 (ha ⟨0, hn⟩)).1
  have h6 : ∑ j ∈ Ico 1 n, (extF a j - extF a (j - 1)) * errF n C s j =
      C * (s * ∑ j ∈ Ico 1 n, (extF a j - extF a (j - 1)) +
        ∑ j ∈ Ico 1 n, (extF a j - extF a (j - 1)) * Real.log (2 + min (j : ℝ) ((n : ℝ) - j))) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by unfold errF; ring
  rw [h6, h3]
  have h7 : s * (a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩) ≤ s * (2 * τ) := mul_le_mul_of_nonneg_left (by linarith) hs
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h7 h2) hC.le
  linarith

/-- half space and threshold family differ by the coupling error and a strip -/
lemma thr_close (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {e : ℕ → ℝ} {η ε : ℝ}
    {μ : Measure (Finset (Fin x.n) × Eucl x.n)} (h : IsCoup x μ e η) {a : Eucl x.n} (ha : ‖a‖ = 1)
    (hm : Monotone fun i => a i) (h0 : ∑ i, a i = 0) (hε : 0 ≤ ε)
    (he : ∑ j ∈ Ico 1 x.n, (extF (fun i => a i) j - extF (fun i => a i) (j - 1)) * e j ≤ ε) :
    μ.real (symmDiff {ω | ω.2 ∈ {g : Eucl x.n | 0 < ⟪a, g⟫}} {ω | ω.1 ∈ thr x.d fun i => a i}) ≤
      ε / sig x + η := by
  have hs := sig_pos hr x hw
  set c := ε / sig x with hc
  have hc0 : 0 ≤ c := by positivity
  have hcs : c * sig x = ε := by rw [hc]; field_simp
  have ha' : ‖-a‖ = 1 := by rw [norm_neg, ha]
  set S : Set (Eucl x.n) := ({g | ⟪a, g⟫ ≤ c} \ {g | ⟪a, g⟫ ≤ 0}) ∪ ({g | ⟪-a, g⟫ ≤ c} \ {g | 0 < ⟪a, g⟫}) with hS
  have hSm : MeasurableSet S := ((isClosed_half a c).measurableSet.diff (isClosed_half a 0).measurableSet).union
    ((isClosed_half (-a) c).measurableSet.diff (isOpen_half a 0).measurableSet)
  have h1 := h.strip (S := symmDiff {ω | ω.2 ∈ {g : Eucl x.n | 0 < ⟪a, g⟫}} {ω | ω.1 ∈ thr x.d fun i => a i}) hSm
    fun ω hω hb hcard => by
      have h2 := abs_le.1 ((abel_close x hm h0 hb hcard).trans he)
      rcases hω with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h3' : 0 < ⟪a, ω.2⟫ := h3
        have h5 : ∑ i ∈ ω.1, a i < 0 := by
          by_contra h6
          have h7 : ω.1 ∈ thr x.d fun i => a i := mem_filter.2 ⟨mem_univ _, hcard, not_lt.1 h6⟩
          exact h4 h7
        refine Or.inl ⟨?_, not_le.2 h3'⟩
        change ⟪a, ω.2⟫ ≤ c
        exact le_of_mul_le_mul_right (by linarith) hs
      · have h3' : ω.1 ∈ thr x.d fun i => a i := h3
        have h5 : 0 ≤ ∑ i ∈ ω.1, a i := (mem_filter.1 h3').2.2
        refine Or.inr ⟨?_, h4⟩
        change ⟪-a, ω.2⟫ ≤ c
        rw [inner_neg_left]
        exact le_of_mul_le_mul_right (by linarith) hs
  have h2 : (stdGaussian (Eucl x.n)).real S ≤ c := by
    have s1 : {g : Eucl x.n | ⟪a, g⟫ ≤ 0} ⊆ {g | ⟪a, g⟫ ≤ c} := fun g hg => le_trans hg hc0
    have s2 : {g : Eucl x.n | 0 < ⟪a, g⟫} ⊆ {g | ⟪-a, g⟫ ≤ c} := fun g hg => by
      change ⟪-a, g⟫ ≤ c
      rw [inner_neg_left]; linarith [show 0 < ⟪a, g⟫ from hg]
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_sdiff s1 (isClosed_half a 0).measurableSet, measureReal_sdiff s2 (isOpen_half a 0).measurableSet,
      stdGaussian_real_inner_Iic ha, stdGaussian_real_inner_Iic ha, stdGaussian_real_inner_Iic ha',
      stdGaussian_real_inner_Ioi ha, Phi_zero]
    have h3 := (abs_le.1 (abs_Phi_sub_le (a := 0) (b := c))).2
    rw [Phi_zero, sub_zero, abs_of_nonneg hc0] at h3
    linarith
  linarith

end LastClose
