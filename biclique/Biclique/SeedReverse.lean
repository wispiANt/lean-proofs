module
public import Biclique.SeedBasic
@[expose] public section
namespace Biclique.Seed
open Finset
set_option maxHeartbeats 180000
set_option maxRecDepth 5000

private def full (W : Finset V) : Finset T :=
  univ.filter fun t => ∀ j, (⟨t,j⟩ : V) ∈ W

private def covered (W : Finset V) := (full W).biUnion pts

private theorem tile_free (W : Finset V) (i : P) (hi : i ∉ covered W)
    (t : T) (ht : t ∈ star i) : ∃ v : V, v.1 = t ∧ v ∉ W := by
  by_contra! h
  apply hi
  exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,fun j => h ⟨t,j⟩ rfl⟩,mem_star.mp ht⟩

private theorem extendY (W : Finset V) (i : P) (hi : i ∉ covered W)
    (v : V) (hv : v.1 ∈ star i) (hw : v ∉ W) :
    ∃ y, Y y ∧ Disjoint y W ∧ v ∈ y := by
  have : Nonempty V := ⟨v⟩
  have h (t : T) (ht : t ∈ star i) : ∃ u : V, u.1 = t ∧ u ∉ W ∧ (t = v.1 → u = v) := by
    by_cases e : t = v.1
    · exact ⟨v,e.symm,hw,fun _ => rfl⟩
    obtain ⟨u,hu,wu⟩ := tile_free W i hi t ht
    exact ⟨u,hu,wu,fun a => (e a).elim⟩
  choose! f hf using h
  refine ⟨(star i).image f,⟨i,?_,?_⟩,?_,mem_image.mpr ⟨_,hv,(hf _ hv).2.2 rfl⟩⟩
  · intro u hu w hh eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
    exact congrArg f (((hf a ha).1.symm.trans eq).trans (hf b hb).1)
  · rw [image_image]
    exact image_congr (g := id) (fun t ht => (hf _ ht).1) |>.trans image_id
  · rw [disjoint_left]
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact (hf a ha).2.1

private theorem supY (v : V) : ∃ y, Y y ∧ v ∈ y := by
  have h : ∀ t, (pts t).Nonempty := by
    intro t
    apply card_pos.mp
    by_cases ht : t < 21
    · rw [pt_len _ (mem_filter.mpr ⟨mem_univ _,ht⟩)]; decide
    · rw [pr_len _ (mem_filter.mpr ⟨mem_univ _,le_of_not_gt ht⟩)]; decide
  obtain ⟨i,hi⟩ := h v.1
  have no : i ∉ covered ∅ := by
    intro hi'
    obtain ⟨t,ht,_⟩ := mem_biUnion.mp hi'
    exact notMem_empty _ ((mem_filter.mp ht).2 ⟨0,by unfold wt; split <;> decide⟩)
  obtain ⟨y,hy,_,hv⟩ := extendY ∅ i no v (mem_star.mpr hi) (notMem_empty _)
  exact ⟨y,hy,hv⟩

private theorem subW (W : Finset V) : expand (full W) ⊆ W := by
  rintro ⟨t,j⟩ h
  exact (mem_filter.mp (mem_expand.mp h)).2 j

private theorem degree (U : Finset P) (S : Finset T)
    (h : ∀ t ∈ S, pts t ⊆ U) :
    ∑ i ∈ U, (star i ∩ S).card = (S ∩ pairs).card*2 + (S ∩ priv).card := by
  rw [inc U S star pts (fun _ _ => mem_star),sumT]
  congr 1
  · rw [sum_congr (g := fun _ => 2) (s₂ := S ∩ pairs) rfl (by
      intro t ht
      rw [inter_eq_left.mpr (h _ (mem_inter.mp ht).1),pt_len _ (mem_inter.mp ht).2])]
    simp
  · rw [sum_congr (g := fun _ => 1) (s₂ := S ∩ priv) rfl (by
      intro t ht
      rw [inter_eq_left.mpr (h _ (mem_inter.mp ht).1),pr_len _ (mem_inter.mp ht).2])]
    simp

private theorem full_degree (W : Finset V) :
    (covered W).card ≤ (full W ∩ pairs).card*2 + (full W ∩ priv).card := by
  rw [← degree (covered W) _ (fun t ht _ hi => mem_biUnion.mpr ⟨t,ht,hi⟩)]
  simpa using sum_le_sum (s := covered W) (f := fun _ => 1)
    (g := fun i => (star i ∩ full W).card) (by
      intro i hi
      obtain ⟨t,ht,h⟩ := mem_biUnion.mp hi
      exact card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_star.mpr h,ht⟩⟩)

private theorem minY (W : Finset V) (hit : Hits Y W) (le : W.card ≤ 11) : X W := by
  have allp : covered W = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (star i).card by rw [st_size]; decide)
    obtain ⟨v,hv,hw⟩ := tile_free W i hi t ht
    obtain ⟨y,hy,dy,_⟩ := extendY W i hi v (hv.symm ▸ ht) hw
    obtain ⟨u,hu,h⟩ := hit y hy
    exact disjoint_left.mp dy hu h
  have cost := card_le_card (subW W)
  rw [cardE] at cost
  have deg := full_degree W
  rw [allp,card_univ,Fintype.card_fin] at deg
  have p : (full W ∩ pairs).card = 3 := by omega
  have q : (full W ∩ priv).card = 1 := by omega
  have eq := eq_of_subset_of_card_le (subW W) (by rw [cardE,p,q]; omega)
  refine ⟨full W,⟨p,q,?_⟩,fun v => (show v ∈ W ↔ v ∈ expand (full W) by conv => lhs; rw [← eq]).trans mem_expand⟩
  intro i
  have total := degree univ (full W) (fun _ _ => subset_univ _)
  rw [p,q,← add_sum_erase _ _ (mem_univ i)] at total
  have pos (j : P) : 1 ≤ (star j ∩ full W).card := by
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp (show j ∈ covered W by rw [allp]; exact mem_univ _)
    exact card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_star.mpr h,ht⟩⟩
  have rem := sum_le_sum (s := univ.erase i) (f := fun _ => 1)
    (g := fun j => (star j ∩ full W).card) (fun j _ => pos j)
  simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin] at rem
  rw [inter_comm]
  have := pos i
  omega

private theorem pair_degree (U : Finset P) (S : Finset T) (hp : S ⊆ pairs)
    (h : ∀ t ∈ S, pts t ⊆ U) :
    S.card*2 ≤ U.card*(U.card-1) := by
  have aux (R : Finset T) (hr : R ⊆ S) :
      ∑ i ∈ U, (star i ∩ R).card = R.card*2 := by
    rw [degree U R (fun t ht => h t (hr ht)), inter_eq_left.mpr (hr.trans hp),
      disjoint_iff_inter_eq_empty.mp (dp.mono_left (hr.trans hp))]
    simp
  rw [← aux S (Subset.refl _)]
  calc
    _ ≤ ∑ _i ∈ U, (U.card - 1) := by
      apply sum_le_sum
      intro i hi
      let R := star i ∩ S
      have sum := aux R inter_subset_right
      rw [← add_sum_erase _ _ hi, inter_eq_right.mpr (show R ⊆ star i from inter_subset_left)] at sum
      have rem : ∑ j ∈ U.erase i, (star j ∩ R).card ≤ ∑ _j ∈ U.erase i, 1 := by
        apply sum_le_sum
        intro j hj
        rw [← common j i (mem_erase.mp hj).1]
        exact card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)
      simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi] at rem
      change R.card ≤ _
      omega
    _ = _ := by simp

private theorem internal (U : Finset P) (S : Finset T) (h : ∀ t ∈ S, pts t ⊆ U) :
    2*(expand S).card ≤ 3*(U.card*(U.card-1)) + 8*U.card := by
  have pair := pair_degree U (S ∩ pairs) inter_subset_right
    (fun t ht => h _ (mem_inter.mp ht).1)
  have cnt := degree U (S ∩ priv) (fun t ht => h _ (mem_inter.mp ht).1)
  rw [inter_eq_left.mpr (show S ∩ priv ⊆ priv from inter_subset_right)] at cnt
  have bound : ∑ i ∈ U, (star i ∩ (S ∩ priv)).card ≤ ∑ _i ∈ U, 2 := by
    apply sum_le_sum
    intro i _
    rw [← st_pr i]
    exact card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right)
  rw [cnt,sum_const,smul_eq_mul] at bound
  rw [cardE]
  omega

private theorem arithmetic (u w l a : ℕ) (hu : u ≤ 7) (hw : 3*u ≤ 2*w)
    (ha : 2*a ≤ 3*(u*(u-1)) + 8*u) (hl : 182 + 3*u ≤ 2*l + 2*w + 2*a) :
    91*8*11 ≤ 88*l + 91*8*w := by
  have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

open scoped Classical in
private theorem resY (W : Finset V) :
    91*8*11 ≤ 88*(live Y W).card + 91*8*W.card := by
  let U := covered W
  let S := univ.filter fun t => pts t ⊆ U
  have sub : full W ⊆ S := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => mem_biUnion.mpr ⟨t,ht,hi⟩⟩
  have incW : expand (full W) ⊆ expand S ∩ W := by
    intro v hv
    exact mem_inter.mpr ⟨mem_expand.mpr (sub (mem_expand.mp hv)),subW _ hv⟩
  have incL : (univ : Finset V) ⊆ live Y W ∪ (expand S ∪ W) := by
    intro v _
    by_cases h : v ∈ expand S ∪ W
    · exact mem_union_right _ h
    have hw : v ∉ W := fun m => h (mem_union_right _ m)
    have bad : ¬ pts v.1 ⊆ U := fun m =>
      h (mem_union_left _ (mem_expand.mpr (mem_filter.mpr ⟨mem_univ _,m⟩)))
    obtain ⟨i,hi,hu⟩ := not_subset.mp bad
    apply mem_union_left
    simp only [live,mem_filter,mem_univ,true_and]
    exact extendY W i hu v (mem_star.mpr hi) hw
  have fc : (univ : Finset V).card = 91 := by
    have all : expand univ = univ := by ext; simp
    rw [← all,cardE,univ_inter,univ_inter]
    decide +kernel
  have lower := (card_le_card incL).trans (card_union_le _ _)
  rw [fc] at lower
  have upper := card_union_add_card_inter (expand S) W
  have cnt := card_le_card incW
  rw [cardE (full W)] at cnt
  have hu : U.card ≤ 7 := U.card_le_univ.trans_eq (Fintype.card_fin 7)
  have hd : U.card ≤ _ := full_degree W
  have wc := card_le_card (subW W)
  rw [cardE] at wc
  exact arithmetic U.card _ _ _ hu (by omega) (internal U S (fun _ ht => (mem_filter.mp ht).2))
    (by omega)

theorem right : Side Y X 8 11 91 88 := ⟨sizeY,supY,minY,resY⟩
end Biclique.Seed
