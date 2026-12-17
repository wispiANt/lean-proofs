module
public import SeparableBalls.Cut

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace
def totallySeparable {d N : ℕ} (c : Fin N → Space d) : Prop :=
  ∀ i j, i ≠ j → ∃ (e : Space d) (b : ℝ), ‖e‖ = 1 ∧
    (∀ x ∈ closedBall (c i) 1, ⟪x, e⟫ ≤ b) ∧
    (∀ x ∈ closedBall (c j) 1, b ≤ ⟪x, e⟫) ∧
    ∀ k, ∀ x ∈ ball (c k) 1, ⟪x, e⟫ ≠ b

def ballHull {d N : ℕ} (c : Fin N → Space d) : Set (Space d) :=
  convexHull ℝ (⋃ i, closedBall (c i) 1)

variable {d N : ℕ} (c : Fin N → Space d)
def centers (s : Finset (Fin N)) := convexHull ℝ (c '' (s : Set (Fin N)))

lemma centers_compact (s : Finset (Fin N)) : IsCompact (centers c s) :=
  (s.finite_toSet.image c).isCompact_convexHull ℝ
lemma centers_convex (s : Finset (Fin N)) : Convex ℝ (centers c s) := convex_convexHull _ _
lemma centers_nonempty {s : Finset (Fin N)} (h : s.Nonempty) : (centers c s).Nonempty := by
  obtain ⟨i,hi⟩ := h
  exact ⟨c i,subset_convexHull ℝ _ (mem_image_of_mem c hi)⟩
lemma centers_mono {s t : Finset (Fin N)} (h : s ⊆ t) : centers c s ⊆ centers c t :=
  convexHull_mono (image_mono h)

lemma hull_eq : ballHull c = body (centers c Finset.univ) := by
  have he : (⋃ i, closedBall (c i) 1) = range c + disk d := by
    ext x
    rw [mem_iUnion, Set.mem_add]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨c i,mem_range_self i,x-c i,by simpa [disk,dist_eq_norm] using hi,
        by abel⟩
    · rintro ⟨_,⟨i,rfl⟩,z,hz,rfl⟩
      exact ⟨i,by simpa [disk,dist_eq_norm] using hz⟩
  rw [ballHull, he, convexHull_add, (disk_convex d).convexHull_eq]
  simp [body, centers]

lemma separate (hc : totallySeparable c) {i j : Fin N} (hij : i ≠ j) :
    ∃ (e : Space d) (b : ℝ), ‖e‖ = 1 ∧ ⟪e,c i⟫ ≤ b-1 ∧ b+1 ≤ ⟪e,c j⟫ ∧
      ∀ k, ⟪e,c k⟫ ≤ b-1 ∨ b+1 ≤ ⟪e,c k⟫ := by
  obtain ⟨e,b,he,hi,hj,hk⟩ := hc i j hij
  have hu : ⟪e,e⟫ = 1 := by simp [he]
  have h := hi (c i + e) (by simp [dist_eq_norm,he])
  have g := hj (c j - e) (by simp [he])
  rw [inner_add_left,hu,real_inner_comm] at h
  rw [inner_sub_left,hu,real_inner_comm] at g
  refine ⟨e,b,he,by linarith,by linarith,fun k => ?_⟩
  by_contra! hn
  apply hk k (c k + (b-⟪e,c k⟫) • e)
  · simp [dist_eq_norm,norm_smul,he,abs_lt]
    constructor <;> linarith
  · rw [inner_add_left, real_inner_smul_left,hu,real_inner_comm]
    ring

lemma lower (hd : 3 ≤ d) (hc : totallySeparable c) (s : Finset (Fin N)) (hs : s.Nonempty) :
    kappa d + 2*((s.card:ℝ)-1)*kappa (d-1) ≤ volume.real (body (centers c s)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases h : s.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    have hv := (measurePreserving_add_left (volume : Measure (Space d)) (-c i)).measure_preimage
      (disk_compact d).measurableSet.nullMeasurableSet
    simp [centers,body,singleton_add,image_add_left,measureReal_def,hv,kappa]
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < s.card by
    have := Finset.card_pos.mpr hs
    omega)
  obtain ⟨e,b,he,hi',hj',hk⟩ := separate c hc ne
  let f := fun i => ⟪e,c i⟫ ≤ b-1
  let a := s.filter f
  let z := s.filter (fun i => ¬ f i)
  have fj : ¬ f j := by unfold f; linarith
  have ai : a.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hi'⟩⟩
  have zj : z.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,fj⟩⟩
  have sa : a ⊂ s := Finset.filter_ssubset.mpr ⟨j,hj,fj⟩
  have sz : z ⊂ s := Finset.filter_ssubset.mpr ⟨i,hi,not_not.mpr hi'⟩
  have left : centers c a ⊆ {x | ⟪e,x⟫ ≤ b-1} := by
    apply convexHull_min _ (convex_halfSpace_le (innerₛₗ ℝ e).isLinear _)
    rintro _ ⟨k,hk',rfl⟩
    exact (Finset.mem_filter.mp hk').2
  have right : centers c z ⊆ {x | b+1 ≤ ⟪e,x⟫} := by
    apply convexHull_min _ (convex_halfSpace_ge (innerₛₗ ℝ e).isLinear _)
    rintro _ ⟨k,hk',rfl⟩
    exact (hk k).resolve_left (Finset.mem_filter.mp hk').2
  have gap (x) (hx : x ∈ centers c a) (y) (hy : y ∈ centers c z) : 2 ≤ ‖y-x‖ := by
    have hu := real_inner_le_norm e (y-x)
    rw [inner_sub_right,he,one_mul] at hu
    linarith [show ⟪e,x⟫ ≤ b-1 from left hx, show b+1 ≤ ⟪e,y⟫ from right hy]
  have hc' := cut hd (centers_compact c a) (centers_compact c z)
    (centers_convex c a) (centers_convex c z) (body_compact (centers_compact c s))
    (body_convex (centers_convex c s)) (body_mono (centers_mono c sa.1))
    (body_mono (centers_mono c sz.1)) (centers_nonempty c ai) (centers_nonempty c zj) gap
  have hn : (a.card : ℝ) + (z.card : ℝ) = s.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) f)
  rw [← hn]
  linarith [ih a sa ai, ih z sz zj]

end SeparableBalls
