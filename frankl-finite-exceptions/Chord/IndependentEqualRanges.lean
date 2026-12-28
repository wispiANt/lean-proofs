module

public import Chord.IndependentConditionHead
public import Chord.IndependentLossDimension
public import Chord.IndependentReductionThreshold

@[expose] public section

/-! Equal ranges at an independent maximum have equal Bernoulli
parameters once the lower-dimensional boundary is excluded. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

theorem weighted_maximum_parameters_interior_of_reduction {n : ℕ} (p : Fin (n+2) → I)
    {w : Fin (n+2) → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    {c x b : ℝ} (hc : 1 ≤ c) (_hx : x ∈ Ioo 0 ((n+2 : ℕ) : ℝ))
    (hdef : x ≤ (∑ i, (p i : ℝ)*w i)-c*b)
    (hred : ExcludesReducedDimension (n+1) c x
      (independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b)) :
    ∀ i, (p i : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  intro i
  let μ (j : Fin (n+2)) := weightedBernoulliUnit (p j) (hw j)
  have hh (z : ℝ) (h : (μ i).measure = Measure.dirac z) : False := by
    have hi : ∀ᵐ y ∂(μ i).measure, y = z := by simp [h,ae_dirac_eq]
    exact (hred.lt_of_constant hc μ hdef i hi).not_ge le_rfl
  refine ⟨(p i).2.1.lt_of_ne (fun h => ?_), (p i).2.2.lt_of_ne (fun h => ?_)⟩
  · have he : p i = 0 := Subtype.ext h.symm
    apply hh 0
    change Ber(w i,0,p i) = Measure.dirac 0
    rw [he,bernoulliMeasure_zero]
  · have he : p i = 1 := Subtype.ext h
    apply hh (w i)
    change Ber(w i,0,p i) = Measure.dirac (w i)
    rw [he,bernoulliMeasure_one]

theorem weighted_maximum_equal_first_two_parameters_of_reduction {n : ℕ} (p : Fin (n+2) → I)
    {w : Fin (n+2) → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    {c x b : ℝ} (hc : 1 ≤ c) (hx : x ∈ Ioo 0 ((n+2 : ℕ) : ℝ))
    (hdef : x ≤ (∑ i, (p i : ℝ)*w i)-c*b)
    (hEq : w 0 = w 1) (hred : ExcludesReducedDimension (n+1) c x
      (independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b))
    (hmax : ∀ p' : Fin (n+2) → I, x ≤ (∑ i, (p' i : ℝ)*w i)-c*b →
      independentLowerTail (fun i => weightedBernoulliUnit (p' i) (hw i)) b ≤
        independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b) :
    p 0 = p 1 := by
  let d := n+2
  let s := w 0
  let μ (i : Fin d) := weightedBernoulliUnit (p i) (hw i)
  let R (b' : ℝ) := independentLowerTail (fun i : Fin n => μ i.succ.succ) b'
  let M := independentLowerTail μ b
  have hp (i : Fin d) : (p i : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    weighted_maximum_parameters_interior_of_reduction p hw hc hx hdef hred i
  have hM : M = bernoulliPairAverage (R b) (R (b-s)) (R (b-s-s)) (p 0) (p 1) := by
    apply independentLowerTail_equal_range_pair
    · rfl
    · change Ber(w 1,0,p 1) = Ber(w 0,0,p 1)
      rw [hEq]
  let P (r t : I) : Fin d → I := Fin.cons r (Fin.cons t (fun i : Fin n => p i.succ.succ))
  let η (r t : I) (i : Fin d) := weightedBernoulliUnit (P r t i) (hw i)
  have hdet (r t : I) (hr : (r : ℝ)+t = (p 0 : ℝ)+p 1) :
      x ≤ (∑ i, (P r t i : ℝ)*w i)-c*b := by
    have he : (∑ i, (P r t i : ℝ)*w i) = ∑ i, (p i : ℝ)*w i := by
      rw [Fin.sum_univ_succ (fun i => (P r t i : ℝ)*w i),
        Fin.sum_univ_succ (fun i => (p i : ℝ)*w i),
        Fin.sum_univ_succ (fun j : Fin (n+1) => (P r t j.succ : ℝ)*w j.succ),
        Fin.sum_univ_succ (fun j : Fin (n+1) => (p j.succ : ℝ)*w j.succ)]
      change (r : ℝ)*w 0+((t : ℝ)*w 1+∑ i : Fin n, (p i.succ.succ : ℝ)*w i.succ.succ) =
        ((p 0 : ℝ)*w 0+((p 1 : ℝ)*w 1+∑ i : Fin n, (p i.succ.succ : ℝ)*w i.succ.succ))
      rw [← hEq,← add_assoc,← add_assoc,← add_mul,← add_mul,hr]
    rwa [he]
  have hTail (r t : I) : independentLowerTail (η r t) b =
      bernoulliPairAverage (R b) (R (b-s)) (R (b-s-s)) r t := by
    apply independentLowerTail_equal_range_pair
    · rfl
    · change Ber(w 1,0,t) = Ber(w 0,0,t)
      rw [hEq]
  apply Subtype.ext
  apply bernoulliPair_equal_of_no_boundary (hp 0) (hp 1)
  · intro r t hr ht hsum
    let r' : I := ⟨r,hr⟩
    let t' : I := ⟨t,ht⟩
    rw [← hM,show bernoulliPairAverage (R b) (R (b-s)) (R (b-s-s)) r t =
      independentLowerTail (η r' t') b from (hTail r' t').symm]
    exact hmax (P r' t') (hdet r' t' hsum)
  · intro r t hr ht hsum hB
    let r' : I := ⟨r,hr⟩
    let t' : I := ⟨t,ht⟩
    rw [← hM,show bernoulliPairAverage (R b) (R (b-s)) (R (b-s-s)) r t =
      independentLowerTail (η r' t') b from (hTail r' t').symm]
    have hstrict (i : Fin d) (y : ℝ) (hμ : (η r' t' i).measure = Measure.dirac y) :
        independentLowerTail (η r' t') b < M := by
      have hi : ∀ᵐ z ∂(η r' t' i).measure, z = y := by simp [hμ,ae_dirac_eq]
      exact hred.lt_of_constant hc (η r' t') (hdet r' t' hsum) i hi
    rcases hB with he | he
    · apply hstrict 0 0
      change Ber(w 0,0,r') = Measure.dirac 0
      rw [show r' = 0 from Subtype.ext he,bernoulliMeasure_zero]
    · apply hstrict 1 (w 1)
      change Ber(w 1,0,t') = Measure.dirac (w 1)
      rw [show t' = 1 from Subtype.ext he,bernoulliMeasure_one]

set_option maxHeartbeats 280000 in
theorem weighted_maximum_equal_parameters_of_equal_ranges_of_reduction {n : ℕ} (p : Fin (n+2) → I)
    {w : Fin (n+2) → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    {c x b : ℝ} (hc : 1 ≤ c) (hx : x ∈ Ioo 0 ((n+2 : ℕ) : ℝ))
    (hdef : x ≤ (∑ i, (p i : ℝ)*w i)-c*b)
    (hred : ExcludesReducedDimension (n+1) c x
      (independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b))
    (hmax : ∀ p' : Fin (n+2) → I, x ≤ (∑ i, (p' i : ℝ)*w i)-c*b →
      independentLowerTail (fun i => weightedBernoulliUnit (p' i) (hw i)) b ≤
        independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b) :
    ∀ i j, w i = w j → p i = p j := by
  intro i j hijRange
  rcases eq_or_ne i j with rfl | hij
  · rfl
  obtain ⟨e,he₀,he₁⟩ := exists_pair_perm_to_front hij
  let q (k : Fin (n+2)) := p (e k)
  let v (k : Fin (n+2)) := w (e k)
  have hV (k : Fin (n+2)) : v k ∈ Icc (0 : ℝ) 1 := hw (e k)
  have hdef' : x ≤ (∑ k, (q k : ℝ)*v k)-c*b := by
    change x ≤ (∑ k, (fun j => (p j : ℝ)*w j) (e k))-c*b
    exact (e.sum_comp (fun j => (p j : ℝ)*w j)).symm ▸ hdef
  have hred' : ExcludesReducedDimension (n+1) c x
      (independentLowerTail (fun k => weightedBernoulliUnit (q k) (hV k)) b) := by
    rw [show independentLowerTail (fun k => weightedBernoulliUnit (q k) (hV k)) b =
      independentLowerTail (fun k => weightedBernoulliUnit (p k) (hw k)) b from
        reindex_independentLowerTail (fun k => weightedBernoulliUnit (p k) (hw k)) e b]
    exact hred
  have hmax' (r : Fin (n+2) → I) (h : x ≤ (∑ k, (r k : ℝ)*v k)-c*b) :
      independentLowerTail (fun k => weightedBernoulliUnit (r k) (hV k)) b ≤
        independentLowerTail (fun k => weightedBernoulliUnit (q k) (hV k)) b := by
    let r' (k : Fin (n+2)) := r (e.symm k)
    have he' : (∑ k, (r' k : ℝ)*w k) = ∑ k, (r k : ℝ)*v k := by
      calc
        _ = ∑ k, (fun j => (r' j : ℝ)*w j) (e k) := (e.sum_comp (fun j => (r' j : ℝ)*w j)).symm
        _ = _ := by simp only [r',v,e.symm_apply_apply]
    let old (j : Fin (n+2)) := weightedBernoulliUnit (r' j) (hw j)
    have hE : independentLowerTail (fun k => weightedBernoulliUnit (r k) (hV k)) b =
        independentLowerTail old b := by
      rw [← reindex_independentLowerTail old e b]
      have hmeasure (k : Fin (n+2)) : (weightedBernoulliUnit (r k) (hV k)).measure =
          (old (e k)).measure := by
        change Ber(v k,0,r k) = Ber(v k,0,r (e.symm (e k)))
        rw [e.symm_apply_apply]
      unfold independentLowerTail
      simp_rw [hmeasure]
    have hTail : independentLowerTail (fun k => weightedBernoulliUnit (q k) (hV k)) b =
        independentLowerTail (fun k => weightedBernoulliUnit (p k) (hw k)) b :=
      reindex_independentLowerTail (fun k => weightedBernoulliUnit (p k) (hw k)) e b
    rw [hE,hTail]
    exact hmax r' (he'.symm ▸ h)
  have hv : v 0 = v 1 := by
    simpa only [v, he₀, he₁] using hijRange
  have h := weighted_maximum_equal_first_two_parameters_of_reduction q hV hc hx hdef' hv hred' hmax'
  change p (e 0) = p (e 1) at h
  simpa only [he₀,he₁] using h

set_option maxHeartbeats 280000 in
theorem weighted_maximum_equal_parameters_of_unit_ranges_of_reduction {n : ℕ} (p : Fin (n+2) → I)
    {w : Fin (n+2) → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    (hw₁ : ∀ i, w i = 1) {c x b : ℝ} (hc : 1 ≤ c) (hx : x ∈ Ioo 0 ((n+2 : ℕ) : ℝ))
    (hdef : x ≤ (∑ i, (p i : ℝ)*w i)-c*b)
    (hred : ExcludesReducedDimension (n+1) c x
      (independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b))
    (hmax : ∀ p' : Fin (n+2) → I, x ≤ (∑ i, (p' i : ℝ)*w i)-c*b →
      independentLowerTail (fun i => weightedBernoulliUnit (p' i) (hw i)) b ≤
        independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b) :
    ∀ i j, p i = p j := by
  intro i j
  exact weighted_maximum_equal_parameters_of_equal_ranges_of_reduction p hw hc hx hdef hred hmax
    i j ((hw₁ i).trans (hw₁ j).symm)

end Chord
