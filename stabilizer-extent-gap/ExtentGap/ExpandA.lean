module
public import ExtentGap.Code

noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap

variable {ι κ : Type} [Fintype ι]

theorem expand_rank (U : BCode ι) (f : (ι → F) →ₗ[F] (κ → F)) :
    dim (U.map f) + dim (U ⊓ LinearMap.ker f) = dim U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

/-- The new dimensions gained by adjoining the image of U to Y. -/
private theorem expand_increment (U Y : BCode ι) (f : (ι → F) →ₗ[F] (ι → F)) :
    dim (Y ⊔ U.map f) + dim (U ⊓ Y.comap f) = dim Y + dim U := by
  let X := U ⊓ Y.comap f
  have e₁ : X.map f = Y ⊓ U.map f := by
    refine le_antisymm (le_inf (Submodule.map_le_iff_le_comap.mpr inf_le_right)
      (Submodule.map_mono inf_le_left)) ?_
    rintro _ ⟨hy, x, hx, rfl⟩
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have e₂ : X ⊓ LinearMap.ker f = U ⊓ LinearMap.ker f := by
    refine le_antisymm (inf_le_inf_right _ inf_le_left) ?_
    intro x hx
    exact ⟨⟨hx.1,show f x ∈ Y from (LinearMap.mem_ker.mp hx.2).symm ▸ Y.zero_mem⟩,hx.2⟩
  have h := expand_rank X f
  rw [e₁,e₂] at h
  have hu := expand_rank U f
  have hy := Submodule.finrank_sup_add_finrank_inf_eq Y (U.map f)
  change _ + dim X = _
  unfold dim at *
  omega

/-- Bound the growth of the product space using a lower bound on the overlap. -/
private theorem expand_cost (U X Y L : BCode ι) (a : ι → F) (hX : X ≤ U)
    (hY : X.map (LinearMap.mulLeft F a) ≤ Y) :
    dim ((Y ⊔ U.map (LinearMap.mulLeft F a))*L) + dim (X*L) ≤ dim (Y*L) + dim (U*L) := by
  let f := LinearMap.mulLeft F a
  have e : U.map f * L ≤ (U*L).map f := by
    refine Submodule.mul_le.mpr ?_
    rintro _ ⟨u,hu,rfl⟩ l hl
    exact ⟨u*l,Submodule.mul_mem_mul hu hl,mul_assoc _ _ _ |>.symm⟩
  have c : X*L ≤ (U*L) ⊓ (Y*L).comap f := by
    refine Submodule.mul_le.mpr ?_
    intro x hx l hl
    refine ⟨Submodule.mul_mem_mul (hX hx) hl,?_⟩
    change a * (x*l) ∈ Y*L
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul (hY ⟨x,hx,rfl⟩) hl
  rw [Submodule.sup_mul,← expand_increment (U*L) (Y*L) f]
  exact Nat.add_le_add (Submodule.finrank_mono (sup_le_sup_left e _))
    (Submodule.finrank_mono c)

private theorem expand_iterate (U L : BCode ι)
    (hmin : ∀ X ≤ U, 10000 * dim (U*L) + 10001 * dim X ≤
      10000 * dim (X*L) + 10001 * dim U) :
    10000 * dim (U*L*L) ≤ 10001 * dim (U*L) := by
  let : Finite (BCode ι) :=
    Finite.of_injective (fun A : BCode ι => (A : Set (ι → F))) SetLike.coe_injective
  let := Fintype.ofFinite (BCode ι)
  let T := univ.filter (fun Y : BCode ι => Y ≤ U*L ∧ 10000 * dim (Y*L) ≤ 10001 * dim Y)
  obtain ⟨Y,hY,hmax⟩ := exists_max_image T dim
    ⟨⊥,mem_filter.mpr ⟨mem_univ _,bot_le,by simp [dim]⟩⟩
  obtain ⟨hle,hb⟩ := (mem_filter.mp hY).2
  suffices U*L ≤ Y by rwa [le_antisymm this hle]
  refine Submodule.mul_le.mpr ?_
  intro u hu a ha
  let f := LinearMap.mulLeft F a
  let X := U ⊓ Y.comap f
  let Z := Y ⊔ U.map f
  have hZ : Z ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,sup_le hle ?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      change a*x ∈ U*L
      rw [mul_comm a x]
      exact Submodule.mul_mem_mul hx ha
    · have hc := expand_cost U X Y L a inf_le_left (Submodule.map_le_iff_le_comap.mpr inf_le_right)
      have hd := expand_increment U Y f
      have hm := hmin X inf_le_left
      change dim (Z*L) + dim (X*L) ≤ _ at hc
      change dim Z + dim X = _ at hd
      omega
  have he : Y = Z := Submodule.eq_of_le_of_finrank_eq le_sup_left
    (le_antisymm (Submodule.finrank_mono le_sup_left) (hmax Z hZ))
  rw [he,mul_comm]
  exact (show U.map f ≤ Z from le_sup_right) ⟨u,hu,rfl⟩

omit [Fintype ι] in
theorem expand_info {A : BCode ι} {I : Finset ι}
    (h : ∀ i ∈ I, ∃ u ∈ A, u i = 1 ∧ ∀ j ∈ I, j ≠ i → u j = 0) :
    Info A I := by
  induction I using Finset.induction_on with
  | empty => exact fun _ => ⟨0,A.zero_mem,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨u,hu,he,hz⟩ := h i (mem_insert_self _ _)
    refine info_extend (ih ?_) hu (fun j hj =>
      hz j (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))) (he ▸ one_ne_zero)
    intro j hj
    obtain ⟨x,hx,hj',hz'⟩ := h j (mem_insert_of_mem hj)
    exact ⟨x,hx,hj',fun k hk => hz' k (mem_insert_of_mem hk)⟩

omit [Fintype ι] in
theorem expand_pivot {A : BCode ι} {I : Finset ι} (h : Info A I)
    {i : ι} (hi : i ∈ I) :
    ∃ u ∈ A, u i = 1 ∧ ∀ j ∈ I, j ≠ i → u j = 0 := by
  obtain ⟨u,hu,he⟩ := h (fun j => if j = i then 1 else 0)
  exact ⟨u,hu,by simpa using he i hi,fun j hj hji => (he _ hj).trans (ite_eq_right hji)⟩

omit [Fintype ι] in
theorem expand_products {A L : BCode ι} {I : Finset ι} (h : Info A I)
    (hl : ∀ i, (∃ x ∈ A, x i ≠ 0) → ∃ l ∈ L, l i = 1) :
    Info (A*L) I := by
  apply expand_info
  intro i hi
  obtain ⟨u,hu,he,hz⟩ := expand_pivot h hi
  obtain ⟨l,hL,hli⟩ := hl i ⟨u,hu,by simp [he]⟩
  exact ⟨u*l,Submodule.mul_mem_mul hu hL,by simp [he,hli],fun j hj hji => by simp [hz j hj hji]⟩

/-- Binary Petridis bound at expansion ratio 1 + 1/10000. -/
theorem expand_small (B L : BCode ι)
    (hl : ∀ i, (∃ x ∈ B, x i ≠ 0) → ∃ l ∈ L, l i = 1)
    (h : 100000 * dim (B*L) ≤ 100001 * dim B) :
    ∃ U ≤ B, dim B ≤ 2 * dim U ∧ 2000 * dim (U*(L*L)) ≤ 2000 * dim U + dim B := by
  let : Finite (BCode ι) :=
    Finite.of_injective (fun A : BCode ι => (A : Set (ι → F))) SetLike.coe_injective
  let := Fintype.ofFinite (BCode ι)
  let T := univ.filter (fun X : BCode ι => X ≤ B)
  let cost := fun X : BCode ι => (10000 : ℤ) * dim (X*L) - 10001 * dim X
  obtain ⟨U,hU,hmin⟩ := exists_min_image T cost
    ⟨B,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have hu := (mem_filter.mp hU).2
  have hm (X : BCode ι) (hx : X ≤ B) :
      10000 * dim (U*L) + 10001 * dim X ≤ 10000 * dim (X*L) + 10001 * dim U := by
    have hh := hmin X (mem_filter.mpr ⟨mem_univ _,hx⟩)
    unfold cost at hh
    omega
  have h₁ := expand_iterate U L (fun X hx => hm X (hx.trans hu))
  have h₂ := hm B le_rfl
  have h₃ := hm (0 : BCode ι) bot_le
  rw [zero_mul, show (0 : BCode ι) = ⊥ from rfl] at h₃
  simp [dim] at h₃
  change 10000 * dim (U*L) ≤ 10001 * dim U at h₃
  obtain ⟨I,hi,_,hc⟩ := info_basis U
  have he := info_le (expand_products hi (L := L) (by
    rintro i ⟨x,hx,he⟩
    exact hl i ⟨x,hu hx,he⟩))
  have hd : dim U ≤ dim B := Submodule.finrank_mono hu
  rw [mul_assoc] at h₁
  exact ⟨U,hu,by omega,by omega⟩

end ExtentGap
