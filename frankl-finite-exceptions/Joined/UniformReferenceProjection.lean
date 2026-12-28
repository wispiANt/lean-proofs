module

public import Joined.EntropyLemmas
public import Joined.EntropySampling

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

/-- Forget the arrangement and retain the union. A reference experiment
with uniform union yields a cost against the full slice. Zero-weight
records are discarded before applying data processing. -/
theorem entropy_project_to_uniform_reference {A B : Type*} [DecidableEq B]
    (S : Finset A) (T : Finset B) (hT : T.Nonempty) (f : A → B) (p q : A → ℝ)
    (hp : IsFiniteLaw S p) (hq : IsFiniteLaw S q)
    (hs : ∀ x ∈ S, 0 < p x → 0 < q x)
    (hmap : ∀ x ∈ S, 0 < q x → f x ∈ T)
    (hu : ∀ y ∈ T, ∑ x ∈ S.filter (fun x => f x = y), q x = (T.card : ℝ)⁻¹) :
    let a (y : B) := ∑ x ∈ S.filter (fun x => f x = y), p x
    IsFiniteLaw T a ∧ cost T a ≤ relativeEntropy S p q := by
  classical
  let P := S.filter fun x => 0 < q x
  intro a
  have hpos : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hp0 (x : A) (hx : x ∈ S) (h : ¬ 0 < q x) : p x = 0 := by
    rcases (hp.1 x hx).eq_or_lt with he | he
    · exact he.symm
    · exact (h (hs x hx he)).elim
  have hq0 (x : A) (hx : x ∈ S) (h : ¬ 0 < q x) : q x = 0 :=
    le_antisymm (le_of_not_gt h) (hq.1 x hx)
  have hP (x : A) (hx : x ∈ P) : f x ∈ T :=
    hmap x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have fiber (w : A → ℝ) (hw : ∀ x ∈ S, ¬ 0 < q x → w x = 0) (y : B) :
      (∑ x ∈ P.filter (fun x => f x = y), w x) =
        ∑ x ∈ S.filter (fun x => f x = y), w x := by
    have hsub : P.filter (fun x => f x = y) ⊆ S.filter (fun x => f x = y) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    apply sum_subset hsub
    intro x hx hx'
    obtain ⟨hxS,hfy⟩ := mem_filter.mp hx
    exact hw x hxS (fun hq => hx' (mem_filter.mpr ⟨mem_filter.mpr ⟨hxS,hq⟩,hfy⟩))
  have him : P.image f = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hP x hx
    · intro hy
      by_contra hnot
      have h₀ : (P.filter fun x => f x = y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun x hx => hnot (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      have h := (fiber q hq0 y).trans (hu y hy)
      rw [h₀,sum_empty] at h
      exact (inv_pos.mpr hpos).ne' h.symm
  have ha : IsFiniteLaw T a := by
    refine ⟨fun y _ => sum_nonneg fun x hx => hp.1 x (mem_filter.mp hx).1, ?_⟩
    dsimp [a]
    simp_rw [← fiber p hp0]
    rw [sum_fiberwise_of_maps_to hP]
    refine (sum_subset (filter_subset _ _) ?_).trans hp.2
    intro x hx hx'
    exact hp0 x hx (fun hq => hx' (mem_filter.mpr ⟨hx,hq⟩))
  refine ⟨ha, ?_⟩
  have h := entropy_data_processing P f p q
    (fun x hx => hp.1 x (mem_filter.mp hx).1)
    (fun x hx => hq.1 x (mem_filter.mp hx).1)
    (fun x hx _ => (mem_filter.mp hx).2)
  rw [him] at h
  simp_rw [fiber p hp0, fiber q hq0] at h
  have hl : relativeEntropy T a (fun y => ∑ x ∈ S.filter (fun x => f x = y), q x) = cost T a := by
    unfold relativeEntropy cost
    exact sum_congr rfl fun y hy => by
      dsimp only
      rw [hu y hy, div_inv_eq_mul]
  have hr : relativeEntropy P p q = relativeEntropy S p q := by
    unfold relativeEntropy
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hx'
    simp [hp0 x hx (fun hq => hx' (mem_filter.mpr ⟨hx,hq⟩))]
  exact hl ▸ hr ▸ h

end WindowRanks
