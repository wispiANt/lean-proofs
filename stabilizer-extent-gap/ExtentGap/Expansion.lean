module
public import ExtentGap.ExpandA

noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem expand_zero {I : Finset ι} {x : ι → F} :
    x ∈ LinearMap.ker (project I) ↔ ∀ i ∈ I, x i = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun he i hi => congrFun he ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩

private theorem expand_det {U : BCode ι} {I S : Finset ι} (h : Determines U I S) :
    dim (U.map (project S)) ≤ I.card := by
  have hi := expand_rank U (project I)
  have hs := expand_rank U (project S)
  have hk : U ⊓ LinearMap.ker (project I) ≤ U ⊓ LinearMap.ker (project S) := by
    intro x hx
    exact ⟨hx.1,expand_zero.mpr (h x hx.1 (expand_zero.mp hx.2))⟩
  have he := Submodule.finrank_mono hk
  have hc := dim_le_card (U.map (project I))
  rw [Fintype.card_coe] at hc
  unfold dim at *
  omega

private def offPivot (U : BCode ι) (I : Finset ι) :=
  univ.filter (fun r => r ∉ I ∧ ∃ x ∈ U, x r ≠ 0)

/-- Orthogonality ensures that the non-pivots on the support determine the code. -/
private theorem offPivot_large {U L : BCode ι}
    (horth : ∀ x ∈ U*L, ∀ y ∈ U, ∑ i, x i * y i = 0)
    (hl : ∀ i, (∃ x ∈ U, x i ≠ 0) → ∃ l ∈ L, l i = 1)
    {I : Finset ι} (hi : Info U I) (hd : Determines U I univ) :
    dim U ≤ (offPivot U I).card := by
  apply det_le
  intro y hy hz
  apply hd y hy
  intro i hi'
  obtain ⟨x,hx,hxi,hx'⟩ := expand_pivot (expand_products hi hl) hi'
  have he := horth x hx y hy
  rw [sum_eq_single_of_mem i (mem_univ _),hxi,one_mul] at he
  · exact he
  intro j _ hji
  by_cases hj : j ∈ I
  · simp [hx' j hj hji]
  · by_cases he : y j = 0
    · simp [he]
    · exact (he (hz j (mem_filter.mpr ⟨mem_univ _,hj,y,hy,he⟩))).elim

/-- Every support coordinate occurs in a systematic generator. -/
private theorem offPivot_witness {U : BCode ι} {I : Finset ι} (hi : Info U I)
    (hd : Determines U I univ) {r : ι} (hr : ∃ x ∈ U, x r ≠ 0) :
    ∃ i ∈ I, ∃ u ∈ U, u i = 1 ∧ u r = 1 ∧ ∀ j ∈ I, j ≠ i → u j = 0 := by
  obtain ⟨x,hx,hxr⟩ := hr
  choose u hu he hz using fun i : I => expand_pivot hi i.property
  let y := ∑ i : I, x i • u i
  have hy : y ∈ U := U.sum_mem fun i _ => U.smul_mem _ (hu i)
  have e : ∀ j ∈ I, y j = x j := by
    intro j hj
    unfold y
    rw [Finset.sum_apply,sum_eq_single_of_mem (⟨j,hj⟩ : I) (mem_univ _)]
    · simp [he]
    · intro k _ hk
      have hne : j ≠ k := fun h => hk (Subtype.ext h.symm)
      simp [hz k j hj hne]
  have hr : y r ≠ 0 := (det_eq hd hy hx e r (mem_univ _)).symm ▸ hxr
  unfold y at hr
  rw [Finset.sum_apply] at hr
  obtain ⟨i,_,hi'⟩ := exists_ne_zero_of_sum_ne_zero hr
  have hnr : u i r ≠ 0 := fun h => hi' (by simp [h])
  exact ⟨i,i.property,u i,hu i,he i,(two_values _).resolve_left hnr,hz i⟩

/-- Independent evaluations after shortening V at J can be isolated by products
vanishing on I. Here J determines all such products. -/
private theorem offPivot_transfer {U V : BCode ι}
    (hs : ∀ i j, i ≠ j → (∃ x ∈ U, x i ≠ 0) → (∃ x ∈ U, x j ≠ 0) →
      ∃ v ∈ V, v i = 0 ∧ v j = 1)
    {I J K : Finset ι} (hi : Info U I) (hd : Determines U I univ)
    (hj : Determines (U*V ⊓ LinearMap.ker (project I)) J univ)
    (hK : K ⊆ offPivot U I) (hk : Info (V ⊓ LinearMap.ker (project J)) K) :
    Info (U*V ⊓ LinearMap.ker (project I)) K := by
  apply expand_info
  intro r hr
  obtain ⟨hri,hr'⟩ := (mem_filter.mp (hK hr)).2
  obtain ⟨i,hi',u,hu,hui,hur,huz⟩ := offPivot_witness hi hd hr'
  have prod (v : ι → F) (hv : v ∈ V) (he : v i = 0) :
      u*v ∈ U*V ⊓ LinearMap.ker (project I) := by
    refine ⟨Submodule.mul_mem_mul hu hv,expand_zero.mpr ?_⟩
    intro j hj'
    by_cases eq : j = i
    · simp [eq,he]
    · simp [huz j hj' eq]
  let W := V ⊓ LinearMap.ker (project J)
  have van (v : ι → F) (hv : v ∈ W) (he : v i = 0) (s : ι) : u s * v s = 0 := by
    apply hj (u*v) (prod v hv.1 he) _ s (mem_univ _)
    intro j hj'
    simp [expand_zero.mp hv.2 j hj']
  obtain ⟨l,hl,hli,hlr⟩ := hs i r (fun he => hri (he ▸ hi')) ⟨u,hu,by simp [hui]⟩ hr'
  refine ⟨u*l,prod l hl hli,by simp [hur,hlr],?_⟩
  intro s hsk hsr
  obtain ⟨v,hv,hvr,hvz⟩ := expand_pivot hk hr
  obtain ⟨w,hw,hws,hwz⟩ := expand_pivot hk hsk
  have hvi : v i = 1 := (two_values _).resolve_left (fun he => by
    simpa [hur,hvr] using van v hv he r)
  suffices u s = 0 by simp [this]
  rcases two_values (w i) with he | he
  · simpa [hws] using van w hw he s
  · have h₀ := van (w-v) (W.sub_mem hw hv) (by simp [he,hvi]) s
    simpa [hws,hvz s hsk hsr] using h₀

private theorem offPivot_bound {U V : BCode ι}
    (hl : ∀ i, (∃ x ∈ U, x i ≠ 0) → ∃ v ∈ V, v i = 1)
    (hs : ∀ i j, i ≠ j → (∃ x ∈ U, x i ≠ 0) → (∃ x ∈ U, x j ≠ 0) →
      ∃ v ∈ V, v i = 0 ∧ v j = 1)
    {I : Finset ι} (hi : Info U I) (hd : Determines U I univ) :
    dim (V.map (project (offPivot U I))) + 2 * dim U ≤ 2 * dim (U*V) := by
  let D := U*V ⊓ LinearMap.ker (project I)
  obtain ⟨J,_,hj,hjc⟩ := info_basis D
  obtain ⟨K,hK,hk,hdk⟩ := info_max (V ⊓ LinearMap.ker (project J)) (offPivot U I)
  have hk' : K.card ≤ dim D := info_le (offPivot_transfer hs hi hd hj hK hk)
  have he : Determines V (J ∪ K) (offPivot U I) := by
    intro v hv hz
    exact hdk v ⟨hv,expand_zero.mpr fun j h => hz j (mem_union_left _ h)⟩
      (fun k h => hz k (mem_union_right _ h))
  have hc := (expand_det he).trans (card_union_le J K)
  have hr : I.card + dim D = dim (U*V) := by
    have ha := expand_rank (U*V) (project I)
    rw [info_map (expand_products hi hl)] at ha
    simpa [dim,D] using ha
  have hdet := det_le hd
  omega

/-- If BL has very small expansion over B and is orthogonal to B, then the
square code of L has small rank on a large set of coordinates. -/
theorem code_expansion (B L : BCode ι)
    (horth : ∀ x ∈ B*L, ∀ y ∈ B, ∑ i, x i * y i = 0)
    (hl : ∀ i, (∃ x ∈ B, x i ≠ 0) → ∃ l ∈ L, l i = 1)
    (hs : ∀ i j, i ≠ j → (∃ x ∈ B, x i ≠ 0) → (∃ x ∈ B, x j ≠ 0) →
      ∃ l ∈ L, l i = 0 ∧ l j = 1)
    (h : 100000 * dim (B*L) ≤ 100001 * dim B) :
    ∃ R : Finset ι, dim B ≤ 2 * R.card ∧ 1000 * dim ((L*L).map (project R)) ≤ dim B := by
  obtain ⟨U,hu,hb,hc⟩ := expand_small B L hl h
  obtain ⟨I,hi,hd,_⟩ := info_basis U
  have hsq : L ≤ L*L := by
    intro x hx
    have he : x*x = x := funext fun i => by
      rcases two_values (x i) with e|e <;> simp [e]
    exact he ▸ Submodule.mul_mem_mul hx hx
  have hmul : U*L ≤ B*L :=
    Submodule.mul_le.mpr (fun _ hx _ hy => Submodule.mul_mem_mul (hu hx) hy)
  have supp (i : ι) : (∃ x ∈ U, x i ≠ 0) → ∃ x ∈ B, x i ≠ 0 := by
    rintro ⟨x,hx,hn⟩
    exact ⟨x,hu hx,hn⟩
  have hlarge := offPivot_large (U := U) (L := L)
    (fun x hx y hy => horth x (hmul hx) y (hu hy))
    (fun i h => hl i (supp i h)) hi hd
  have hbound := offPivot_bound (U := U) (V := L*L) (by
    intro i h
    obtain ⟨l,hL,he⟩ := hl i (supp i h)
    exact ⟨l,hsq hL,he⟩) (by
    intro i j hij hi hj
    obtain ⟨l,hL,he⟩ := hs i j hij (supp i hi) (supp j hj)
    exact ⟨l,hsq hL,he⟩) hi hd
  exact ⟨offPivot U I,by omega,by omega⟩

end ExtentGap
