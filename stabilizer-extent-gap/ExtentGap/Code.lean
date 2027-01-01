module
public import ExtentGap.Count
noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap
abbrev F := ZMod 2
abbrev BCode (ι : Type) := Submodule F (ι → F)
abbrev dim {ι : Type} (A : BCode ι) := finrank F A
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem code_card (A : BCode ι) [Fintype A] : Fintype.card A = 2^dim A := by
  rw [Fintype.card_congr (Module.finBasis F A).equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]

def project (I : Finset ι) : (ι → F) →ₗ[F] (I → F) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Info (A : BCode ι) (I : Finset ι) :=
  ∀ g : ι → F, ∃ x ∈ A, ∀ i ∈ I, x i = g i

omit [Fintype ι] in
theorem info_map {A : BCode ι} {I : Finset ι} (h : Info A I) :
    A.map (project I) = ⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨x,hx,he⟩ := h (fun i => if hi : i ∈ I then y ⟨i,hi⟩ else 0)
  exact ⟨x,hx,funext fun i => (he _ i.property).trans (dite_eq_left i.property)⟩

theorem info_le {A : BCode ι} {I : Finset ι} (h : Info A I) : I.card ≤ dim A := by
  have e := Submodule.finrank_map_le (project I) A
  rw [info_map h] at e
  simpa [dim] using e

def Determines (A : BCode ι) (I S : Finset ι) :=
  ∀ x ∈ A, (∀ i ∈ I, x i = 0) → ∀ i ∈ S, x i = 0

omit [Fintype ι] in
theorem info_extend {A : BCode ι} {I : Finset ι} (h : Info A I)
    {x : ι → F} (hx : x ∈ A) (hz : ∀ i ∈ I, x i = 0) {j} (hj : x j ≠ 0) :
    Info A (insert j I) := by
  intro g
  obtain ⟨u,hu,he⟩ := h g
  refine ⟨u + (g j - u j) • x,A.add_mem hu (A.smul_mem _ hx),?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simp [(two_values (x i)).resolve_left hj]
  · simp [he i hi,hz i hi]

omit [Fintype ι] in
theorem info_max (A : BCode ι) (S : Finset ι) :
    ∃ I ⊆ S, Info A I ∧ Determines A I S := by
  let T := S.powerset.filter (Info A)
  obtain ⟨I,hI,hm⟩ := exists_max_image T card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ⟨0,A.zero_mem,by simp⟩⟩⟩
  obtain ⟨hS,hi⟩ := mem_filter.mp hI
  refine ⟨I,mem_powerset.mp hS,hi,?_⟩
  intro x hx hz j hj
  by_contra hn
  have hh := hm (insert j I) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hj (mem_powerset.mp hS)),info_extend hi hx hz hn⟩)
  rw [card_insert_of_notMem (fun h => hn (hz j h))] at hh
  omega

omit [Fintype ι] in
theorem det_eq {A : BCode ι} {I S : Finset ι} (h : Determines A I S)
    {x y} (hx : x ∈ A) (hy : y ∈ A) (he : ∀ i ∈ I, x i = y i) :
    ∀ i ∈ S, x i = y i := by
  simpa only [Pi.sub_apply,sub_eq_zero] using
    h _ (A.sub_mem hx hy) (fun i hi => sub_eq_zero.mpr (he i hi))

theorem det_le {A : BCode ι} {I : Finset ι} (h : Determines A I univ) :
    dim A ≤ I.card := by
  let f := fun x : A => project I x.val
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => det_eq h x.property y.property
      (fun j hj => congrFun he ⟨j,hj⟩) i (mem_univ i))
  have hh := Fintype.card_le_of_injective f hf
  rw [code_card,Fintype.card_fun,Fintype.card_coe,ZMod.card] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

theorem info_basis (A : BCode ι) :
    ∃ I : Finset ι, Info A I ∧ Determines A I univ ∧ I.card = dim A := by
  obtain ⟨I,_,hi,hd⟩ := info_max A univ
  exact ⟨I,hi,hd,le_antisymm (info_le hi) (det_le hd)⟩

theorem dim_le_card (A : BCode ι) : dim A ≤ Fintype.card ι :=
  le_trans (det_le (I := univ) (fun _ _ h => h)) (card_univ.le)

theorem dim_sup_le (A B : BCode ι) : dim (A ⊔ B) ≤ dim A + dim B :=
  (Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq A B).le

end ExtentGap
