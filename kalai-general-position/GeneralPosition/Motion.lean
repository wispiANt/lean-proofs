module

public import GeneralPosition.Cell

@[expose] public section

open Filter Set Function Topology
namespace Cascade
variable {d r : ℕ} {X : Finset (Point d)} {x z : Point d}

/-- First-order feasible displacement of a convex representation. Coefficients
at unused labels can only increase. -/
def Feasible (A : Set (Point d)) (x z : Point d) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → Point d) (w a : I → ℝ),
    range p ⊆ A ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, w i = 0 → 0 ≤ a i) ∧
    ∑ i, w i = 1 ∧ ∑ i, a i = 0 ∧ ∑ i, w i • p i = x ∧ ∑ i, a i • p i = z

theorem Feasible.move {A : Set (Point d)} (h : Feasible A x z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • z ∈ convexHull ℝ A := by
  obtain ⟨I,inst,p,w,a,hp,hw,ha,h1,h0,hx,hz⟩ := h
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ w i + t * a i := by
    apply eventually_all.mpr
    intro i
    rcases (hw i).eq_or_lt with he | he
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact add_nonneg (hw i) (mul_nonneg (le_of_lt ht) (ha i he.symm))
    · have hc : ContinuousAt (fun t : ℝ => w i + t * a i) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      exact ((continuousAt_const.eventually_lt hc (by simpa using he)).filter_mono
        nhdsWithin_le_nhds).mono fun _ ht => ht.le
  filter_upwards [hn] with t ht
  have ho : ∑ i, (w i + t * a i) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h0, mul_zero, add_zero]
  have hm := (convex_convexHull ℝ A).sum_mem (fun i _ => ht i) ho
    (fun i _ => subset_convexHull ℝ A (hp (mem_range_self i)))
  simpa only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hx, hz] using hm

theorem no_motion (hm : dimH (cell X x) = dimH (T X r))
    (A : Fin r → Set (Point d)) (hs : ∀ i, A i ⊆ ↑X)
    (hd : Pairwise (Disjoint on A)) (hx : ∀ i, x ∈ convexHull ℝ (A i))
    (hz : ∀ i, Feasible (A i) x z) : z ∈ vectorSpan ℝ (cell X x) := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, x + t • z ∈ convexHull ℝ (A i) :=
    eventually_all.mpr fun i => (hz i).move
  obtain ⟨t, ht, hy⟩ := (eventually_mem_nhdsWithin.and he).exists
  have h := AffineSubspace.vsub_mem_direction (packing_no_escape hm A hs hd hx hy)
    (subset_affineSpan ℝ _ (mem_cell X x))
  rw [direction_affineSpan, vsub_eq_sub, add_sub_cancel_left] at h
  exact (Submodule.smul_mem_iff _ (ne_of_gt (show 0 < t from ht))).mp h

/-- The row quotient condition, written before taking quotients. -/
theorem feasible_of_cone {I J : Type} [Fintype I] [Fintype J]
    (p : I → Point d) (q : J → Point d) (w : I → ℝ) (b : J → ℝ)
    (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∑ i, w i • p i = x)
    (hb : ∀ j, 0 ≤ b j)
    (hz : z - ∑ j, b j • (q j - x) ∈ vectorSpan ℝ (range p)) :
    Feasible (range p ∪ range q) x z := by
  classical
  obtain ⟨s,u,hu,he⟩ := (mem_vectorSpan_iff_eq_weightedVSub ℝ).mp hz
  rw [Finset.weightedVSub_eq_linear_combination _ hu] at he
  let a := fun i => if i ∈ s then u i else 0
  have ha : ∑ i, a i = 0 := by simpa [a, ← Finset.sum_filter] using hu
  have hv : ∑ i, a i • p i = z - ∑ j, b j • (q j - x) := by
    rw [he]
    simp [a, ite_smul]
  let B := ∑ j, b j
  refine ⟨I ⊕ J, inferInstance, Sum.elim p q, Sum.elim w (fun _ => 0),
    Sum.elim (fun i => a i - B * w i) b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i|j,rfl⟩
    · exact Or.inl (mem_range_self i)
    · exact Or.inr (mem_range_self j)
  · rintro (i|j)
    · exact (hw i).le
    · exact le_rfl
  · rintro (i|j) h
    · exact ((hw i).ne' h).elim
    · exact hb j
  · simp [Fintype.sum_sum_type, h1]
  · simp [Fintype.sum_sum_type, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, h1, B]
  · simp [Fintype.sum_sum_type, hx]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hv, hx]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, B]
    abel

end Cascade
