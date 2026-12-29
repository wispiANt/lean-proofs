module

public import GeneralPosition.Switch

@[expose] public section

open Finset Module
namespace Cascade
noncomputable section
variable {d : ℕ} {X : Finset (Point d)} {x : Point d} {S B : Finset (Point d)}

theorem Support.dirs (h : Support x ↑S) :
    vectorSpan ℝ (S : Set (Point d)) =
      Submodule.span ℝ ((fun y => y - x) '' (S : Set (Point d))) := by
  rw [← vectorSpan_insert_eq_vectorSpan h.affine,
    vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert x _)]
  simp

theorem Support.cell_sub (h : Support x ↑S) (hs : S ⊆ X) :
    vectorSpan ℝ (cell X x) ≤ vectorSpan ℝ (S : Set (Point d)) := by
  have hh := vectorSpan_mono ℝ (show cell X x ⊆ convexHull ℝ (S : Set (Point d)) from
    fun _ hy => hy _ (coe_subset.mpr hs) h.mem)
  rwa [← direction_affineSpan,← direction_affineSpan,affineSpan_convexHull,
    direction_affineSpan,direction_affineSpan] at hh

theorem Support.common_dim (h : Support x ↑S) (hb : Support x ↑B) (hg : GeneralPosition X)
    (hs : S ⊆ X) (hB : B ⊆ X) (hn : (S ∪ B).card = d + 2) :
    finrank ℝ ↥(vectorSpan ℝ (S : Set (Point d)) ⊓ vectorSpan ℝ (B : Set (Point d))) =
      (S ∩ B).card := by
  have hl := h.size
  have hr := hb.size
  rw [Set.ncard_coe_finset] at hl hr
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (S : Set (Point d))) (vectorSpan ℝ (B : Set (Point d)))
  have hu : vectorSpan ℝ (S : Set (Point d)) ⊔ vectorSpan ℝ (B : Set (Point d)) =
      vectorSpan ℝ ((S ∪ B : Finset _) : Set (Point d)) := by
    have hx := affineSpan_mono ℝ (show (S : Set (Point d)) ⊆
      ((S ∪ B : Finset _) : Set (Point d)) from coe_subset.mpr subset_union_left) h.affine
    rw [h.dirs,hb.dirs,← vectorSpan_insert_eq_vectorSpan hx,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert x _)]
    simp [Set.image_union,Submodule.span_union]
  rw [hu] at he
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (show d+1 ≤ (S ∪ B).card by omega)
  have hip := hg D (hd.trans (union_subset hs hB)) hc.le
  let _ : Nonempty ↥D := (card_pos.mp (show 0 < D.card by omega)).to_subtype
  have hdim := hip.finrank_vectorSpan_add_one
  rw [show Set.range (fun y : ↥D => y.val) = (D : Set _) by ext; simp,Fintype.card_coe] at hdim
  have hle := Submodule.finrank_mono (vectorSpan_mono ℝ (coe_subset.mpr hd))
  have hmax := (vectorSpan ℝ ((S ∪ B : Finset _) : Set (Point d))).finrank_le
  rw [show finrank ℝ (Point d) = d by simp [Point]] at hmax
  have := card_union_add_card_inter S B
  omega

namespace Chart
variable (C : Chart x S)

def slope (i : Point d) : Point d →ₗ[ℝ] ℝ :=
  (C.coord i).comp (LinearMap.inl ℝ _ _)

theorem slope_eval {i y : Point d} (hi : i ∈ S) (hy : y ∈ S) :
    C.slope i (y-x) = (if i = y then 1 else 0) / C.w y - 1 := by
  have hz := C.at_vertex i hi y hy
  rw [map_smul,smul_eq_mul] at hz
  change C.coord i (y-x,0) = _
  rw [show (y-x,(0:ℝ)) = liftPoint y - liftPoint x by simp [liftPoint],map_sub,
    C.at_center i hi,← hz,mul_div_cancel_left₀ _ (C.pos y hy).ne']

include C in
theorem common_span (h : Support x ↑S) (hb : Support x ↑B) (hg : GeneralPosition X)
    (hs : S ⊆ X) (hB : B ⊆ X) (hn : (S ∪ B).card = d + 2)
    {i : Point d} (hi : i ∈ S \ B) :
    vectorSpan ℝ (S : Set (Point d)) ⊓ vectorSpan ℝ (B : Set (Point d)) =
      Submodule.span ℝ (Set.range (fun y : ↥(S ∩ B) => y.val - x)) := by
  have hind : LinearIndependent ℝ (fun y : ↥(S ∩ B) => y.val - x) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw z
    let L := C.slope z.val - C.slope i
    have he (y : ↥(S ∩ B)) :
        L (y.val - x) = if z = y then 1 / C.w y.val else 0 := by
      obtain ⟨hy,hy'⟩ := mem_inter.mp y.property
      obtain ⟨his,hib⟩ := mem_sdiff.mp hi
      have hne : i ≠ y.val := fun h => hib (h.symm ▸ hy')
      rw [LinearMap.sub_apply,C.slope_eval (mem_inter.mp z.property).1 hy,
        C.slope_eval his hy]
      by_cases h : z = y
      · simp [h,hne]
      simp [hne,h,show z.val ≠ y.val from fun h' => h (Subtype.ext h')]
    have hz := congrArg L hw
    simp only [map_sum,map_smul,he,smul_eq_mul,mul_ite,mul_zero,sum_ite_eq,
      mem_univ,ite_true,map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right (one_div_ne_zero (C.pos _ (mem_inter.mp z.property).1).ne')
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [h.dirs,hb.dirs]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact ⟨Submodule.subset_span ⟨_,(mem_inter.mp y.property).1,rfl⟩,
      Submodule.subset_span ⟨_,(mem_inter.mp y.property).2,rfl⟩⟩
  rw [h.common_dim hb hg hs hB hn]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hind).symm.trans (Fintype.card_coe _)

def profile (X : Finset (Point d)) (i : Point d) :=
  (C.slope i).domRestrict (vectorSpan ℝ (cell X x))

theorem tied (h : Support x ↑S) (hb : Support x ↑B) (hg : GeneralPosition X)
    (hs : S ⊆ X) (hB : B ⊆ X) (hn : (S ∪ B).card = d + 2)
    {i j : Point d} (hi : i ∈ S \ B) (hj : j ∈ S \ B) :
    C.profile X i = C.profile X j := by
  have hle := le_inf (h.cell_sub hs) (hb.cell_sub hB)
  rw [C.common_span h hb hg hs hB hn hi] at hle
  have he : Submodule.span ℝ (Set.range (fun y : ↥(S ∩ B) => y.val - x)) ≤
      LinearMap.ker (C.slope i - C.slope j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨hy,hy'⟩ := mem_inter.mp y.property
    have hin : i ≠ y.val := fun h => (mem_sdiff.mp hi).2 (h.symm ▸ hy')
    have hjn : j ≠ y.val := fun h => (mem_sdiff.mp hj).2 (h.symm ▸ hy')
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,
      C.slope_eval (mem_sdiff.mp hi).1 hy,C.slope_eval (mem_sdiff.mp hj).1 hy]
    simp [hin,hjn]
  exact LinearMap.ext fun z => sub_eq_zero.mp (he (hle z.property))

open Classical in
theorem profile_count (h : Support x ↑S) (hs : S ⊆ X) :
    finrank ℝ (vectorSpan ℝ (cell X x)) + 1 ≤ (S.image (C.profile X)).card := by
  classical
  let H := vectorSpan ℝ (cell X x)
  let P := S.image (C.profile X)
  let L : H × ℝ →ₗ[ℝ] (↥P → ℝ) :=
    { toFun := fun z i => i.val z.1 + z.2
      map_add' := by intro a b; ext i; simp; ring
      map_smul' := by intro a b; ext i; simp [mul_add] }
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨z,t⟩ hz
    have he (i) (hi : i ∈ S) : C.coord i (z.val,0) + t = 0 :=
      congrFun hz ⟨C.profile X i,mem_image_of_mem _ hi⟩
    have hr : C.rebuild ((z.val,0) + t • liftPoint x) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [map_add,map_smul,C.at_center i hi,smul_eq_mul,mul_one,he i hi,zero_smul]
    rw [map_add,map_smul,C.rebuild_direction (h.cell_sub hs z.property),C.rebuild_center] at hr
    have ht : t = 0 := by simpa [liftPoint] using congrArg Prod.snd hr
    subst t
    simp at hr
    exact Prod.ext hr rfl
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_coe] at hh
  exact hh

open Classical in
theorem profile_excess (h : Support x ↑S) (hs : S ⊆ X) :
    S.card - (S.image (C.profile X)).card + rowRank (S : Set (Point d)) ≤ transverse X x := by
  classical
  have he := C.profile_count h hs
  have hl := card_image_le (s := S) (f := C.profile X)
  unfold rowRank transverse
  rw [Set.ncard_coe_finset]
  have hm := h.size
  rw [Set.ncard_coe_finset] at hm
  have ht := (vectorSpan ℝ (S : Set (Point d))).finrank_le
  rw [show finrank ℝ (Point d) = d by simp [Point]] at ht
  omega

end Chart
end
end Cascade
