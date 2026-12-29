module

public import GeneralPosition.Statements
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section
open Set Module
open scoped RealInnerProductSpace
namespace Cascade

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem support_plane {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s)
    (hm : ∀ y ∈ convexHull ℝ s, ‖x‖ ≤ ‖y‖) (y : E) (hy : y ∈ s) :
    ⟪x,x⟫ ≤ ⟪x,y⟫ := by
  let _ : Nonempty (convexHull ℝ s) := ⟨⟨x,hx⟩⟩
  have he : ‖(0:E)-x‖ = ⨅ z : convexHull ℝ s, ‖(0:E)-z.val‖ := by
    simp only [zero_sub, norm_neg]
    exact le_antisymm (le_ciInf fun z => hm z z.property)
      (ciInf_le (f := fun z : convexHull ℝ s => ‖z.val‖) ⟨(0:ℝ), by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩ ⟨x,hx⟩)
  have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hx).mp he
    y (subset_convexHull ℝ s hy)
  simpa [inner_neg_left, inner_sub_right] using h

/-- A nearest point different from zero needs at most dim E vertices. -/
private theorem sparse_nearest {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s)
    (hne : x ≠ 0) (hm : ∀ y ∈ convexHull ℝ s, ‖x‖ ≤ ‖y‖) :
    ∃ (J : Type) (_ : Fintype J) (p : J → E), range p ⊆ s ∧
      x ∈ convexHull ℝ (range p) ∧ Fintype.card J ≤ finrank ℝ E := by
  obtain ⟨J, inst, p, w, hp, hi, hw, ho, hs⟩ := eq_pos_convex_span_of_mem_convexHull hx
  refine ⟨J, inst, p, hp, ?_, ?_⟩
  · rw [← hs]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => (hw j).le) ho
      (fun j _ => subset_convexHull ℝ _ (mem_range_self j))
  have h0 : ∑ j, w j * (⟪x,p j⟫ - ⟪x,x⟫) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ho, one_mul,
      ← real_inner_smul_right, ← inner_sum, hs, sub_self]
  have h1 : ∀ j, ⟪x,p j⟫ = ⟪x,x⟫ := by
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i).le
      (sub_nonneg.mpr (support_plane hx hm _ (hp (mem_range_self i)))))).mp h0 j (Finset.mem_univ j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (hw j).ne')
  have hl : LinearIndependent ℝ p := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have hg' := congrArg (fun y : E => ⟪x,y⟫) hg
    simp only [inner_sum, real_inner_smul_right, h1, ← Finset.sum_mul, inner_zero_right] at hg'
    have hz := (mul_eq_zero.mp hg').resolve_right (mt inner_self_eq_zero.mp hne)
    exact (affineIndependent_iff_of_fintype ℝ p).mp hi g hz
      ((Finset.univ.weightedVSub_eq_linear_combination hz).trans hg)
  exact hl.fintype_card_le_finrank

/-- Finite colorful Carathéodory. Choose the closest point in the union
of all rainbow hulls, then change a color absent from its small support. -/
theorem colorful {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
    (v : I → K → E) (hc : finrank ℝ E < Fintype.card I)
    (hv : ∀ i, (0:E) ∈ convexHull ℝ (range (v i))) :
    ∃ f : I → K, (0:E) ∈ convexHull ℝ (range fun i => v i (f i)) := by
  classical
  let H := fun f : I → K => convexHull ℝ (range fun i => v i (f i))
  have hk : IsCompact (⋃ f, H f) := isCompact_iUnion fun f =>
    (finite_range (fun i => v i (f i))).isCompact_convexHull ℝ
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hc)
  obtain ⟨k⟩ := ‹Nonempty K›
  have hn : (⋃ f, H f).Nonempty :=
    ⟨v i k, mem_iUnion.mpr ⟨fun _ => k, subset_convexHull ℝ _ ⟨i, rfl⟩⟩⟩
  obtain ⟨x, h, hm⟩ := hk.exists_isMinOn hn continuous_norm.continuousOn
  obtain ⟨f, hx⟩ := mem_iUnion.mp h
  refine ⟨f, ?_⟩
  by_cases h0 : x = 0
  · exact h0 ▸ hx
  obtain ⟨J, inst, p, hp, hx', hj⟩ := sparse_nearest hx h0
    (fun y hy => hm (mem_iUnion.mpr ⟨f,hy⟩))
  choose g hg using fun j => hp (mem_range_self j)
  have hnots : ¬Function.Surjective g :=
    fun hs => (hj.trans_lt hc).not_ge (Fintype.card_le_of_surjective g hs)
  obtain ⟨a,ha⟩ := not_forall.mp hnots
  have hall : range (v a) ⊆ {y | ⟪x,x⟫ ≤ ⟪x,y⟫} := by
    rintro _ ⟨b,rfl⟩
    let u := Function.update f a b
    have hu : x ∈ H u := by
      apply convexHull_mono _ hx'
      rintro _ ⟨j,rfl⟩
      have hja : g j ≠ a := fun he => ha ⟨j,he⟩
      exact ⟨g j, by simp [u, Function.update_of_ne hja, hg]⟩
    exact support_plane hu (fun y hy => hm (mem_iUnion.mpr ⟨u,hy⟩)) _
      ⟨a, by simp [u]⟩
  have hh : ⟪x,x⟫ ≤ ⟪x,(0:E)⟫ :=
    convexHull_min hall (convex_halfSpace_ge (innerSL ℝ x).isLinear _) (hv a)
  rw [inner_zero_right] at hh
  exact (h0 (inner_self_eq_zero.mp (le_antisymm hh real_inner_self_nonneg))).elim

end Cascade
