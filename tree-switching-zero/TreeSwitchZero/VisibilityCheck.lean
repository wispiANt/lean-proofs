module

public import TreeSwitchZero.VisibilityTable

@[expose] public section


/-! Soundness of the local visibility certificates. Extra labels do no
harm because each costs two units in the estimate, and can contribute
at most one label to the lower bound on visibility. -/
namespace TreeSwitchZero.Visibility
open Polynomial Finset Matrix TreeSwitch TreePilot CensusCheck Module
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {N : V → Finset V} {t : Table V I}

theorem visible_of_detected (A : Matrix V V ℝ) (ha : A.IsSymm)
    (l : ℝ) (hr : l ∈ A.charpoly.roots) (v : V)
    (det : ∀ x : V → ℝ, A *ᵥ x = l • x → x ≠ 0 → x v ≠ 0) :
    minpoly ℚ l ∈ visibleSimple A v := by
  obtain ⟨x,hx,hn⟩ := (root_iff_vector A ha l).mp hr
  have hv := det x hx hn
  refine mem_filter.mpr ⟨mem_image.mpr ⟨l, Multiset.mem_toFinset.mpr hr, rfl⟩,
    l, rfl, ?_, ?_⟩
  · let E := End.eigenspace A.mulVecLin l
    let a : E := ⟨x, End.mem_eigenspace_iff.mpr hx⟩
    rw [root_count _ (isHermitian_iff_isSymm.mpr ha),
      finrank_eq_one_iff_of_ne_zero a (fun h => hn (congrArg Subtype.val h)), eq_top_iff]
    intro b _
    let r := b.val v / x v
    have hr' : r * x v = b.val v := div_mul_cancel₀ _ hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r, sub_eq_zero.mp ?_⟩
    by_contra h
    let d : E := r • a - b
    have dn : d.val ≠ 0 := fun he => h (Subtype.ext he)
    exact det d.val (End.mem_eigenspace_iff.mp d.property) dn (sub_eq_zero.mpr hr')
  · unfold supportAt
    exact mem_filter.mpr ⟨mem_univ _, x, hx, hv⟩

theorem local_count (A : Matrix V V ℝ) (v : V) (F D : Finset ℚ[X])
    (sub : blocks A ⊆ F)
    (cover : D ⊆ visibleSimple A v ∪ (F \ blocks A))
    (ineq : 2 * F.card ≤ Fintype.card V + D.card + 1)
    (eq : 2 * F.card = Fintype.card V + D.card + 1 → X - 1 ∈ F ∧ X - 1 ∉ D) :
    LocalAt A v := by
  have le := (card_le_card cover).trans (card_union_le _ _)
  rw [card_sdiff_of_subset sub] at le
  have h := card_le_card sub
  refine ⟨by omega, ?_⟩
  intro he
  have all := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨hm,hn⟩ := eq (by omega)
  simp [← all] at cover
  have exactD := eq_of_subset_of_card_le cover (by omega)
  exact ⟨all.symm ▸ hm, exactD ▸ hn⟩

theorem check (N : V → Finset V) (t : Table V I)
    (ir : ∀ i, Irreducible (monicPoly (t.f i))) (h : Valid N t) (hc : Counts t) :
    ∀ v, LocalAt (realAdj N) v := by
  intro v
  have inj := monicPoly_injective
  refine local_count (realAdj N) v ((labels t).image monicPoly)
    ((shown t v).image monicPoly) (covered h ir) ?_ ?_ ?_
  · intro f hf
    obtain ⟨cs,hcs,rfl⟩ := mem_image.mp hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hcs
    by_cases hb : monicPoly (t.f i) ∈ blocks (realAdj N)
    · obtain ⟨l,hl,he⟩ := mem_image.mp hb
      refine mem_union_left _ ?_
      have hv := visible_of_detected _ (symm_of_valid h) l (Multiset.mem_toFinset.mp hl) v
        (detected h ir (mem_filter.mp hi).2 l he)
      rwa [he] at hv
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)), hb⟩)
  · rw [card_image_of_injective _ inj,card_image_of_injective _ inj]
    exact (hc v).1
  · rw [card_image_of_injective _ inj,card_image_of_injective _ inj]
    intro he
    obtain ⟨hm,hn⟩ := (hc v).2 he
    have mark : monicPoly [-1] = X - 1 := by simp [monicPoly,sub_eq_add_neg]
    rw [← mark]
    refine ⟨mem_image_of_mem _ hm, ?_⟩
    intro hv
    obtain ⟨f,hf,heq⟩ := mem_image.mp hv
    exact hn (inj heq ▸ hf)

end TreeSwitchZero.Visibility
