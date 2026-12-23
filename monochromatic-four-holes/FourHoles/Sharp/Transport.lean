module
public import FourHoles.Sharp.Projective
@[expose] public section
namespace FourHoles.CornerGeometry.Chart
open scoped Classical
variable {R B S T : Finset Point} (c : Chart)

theorem liftSet (sub : T ⊆ S.image c.map) :
    ∃ A ⊆ S, A.image c.map = T := by
  refine ⟨S.filter (fun p => c.map p ∈ T),Finset.filter_subset _ _,?_⟩
  ext q
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (sub h)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩,rfl⟩

theorem mapGP (inj : Set.InjOn c.map S)
    (areaNZ : ∀ a ∈ S, ∀ b ∈ S, ∀ q ∈ S, area a b q ≠ 0 → area (c.map a) (c.map b) (c.map q) ≠ 0)
    (gp : GeneralPosition S) : GeneralPosition (S.image c.map) := by
  intro T sub card
  obtain ⟨A,h,rfl⟩ := c.liftSet sub
  rw [Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr h))] at card
  obtain ⟨a,ha,b,hb,q,hq,ne⟩ := gp A h card
  exact ⟨_,Finset.mem_image_of_mem c.map ha,_,Finset.mem_image_of_mem c.map hb,_,
    Finset.mem_image_of_mem c.map hq,areaNZ a (h ha) b (h hb) q (h hq) ne⟩

theorem mapDisjoint (inj : Set.InjOn c.map (↑(R ∪ B : Finset Point) : Set Point))
    (d : Disjoint R B) : Disjoint (R.image c.map) (B.image c.map) := by
  apply Finset.disjoint_left.mpr
  intro p hp h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp h
  have e := inj (Finset.mem_union.mpr (.inr hy)) (Finset.mem_union.mpr (.inl hx)) eq
  exact Finset.disjoint_left.mp d hx (e ▸ hy)

theorem mapAvoid (sub : (↑(R ∪ B : Finset Point) : Set Point) ⊆ c.domain)
    (inj : Set.InjOn c.map (↑(R ∪ B : Finset Point) : Set Point))
    (no : ¬HasHole R B) : ¬HasHole (R.image c.map) (B.image c.map) := by
  rintro ⟨q,card,col,ext,emp⟩
  have hq : q ⊆ (R ∪ B).image c.map := by
    rw [Finset.image_union]
    exact col.elim (fun t => t.trans Finset.subset_union_left) (fun t => t.trans Finset.subset_union_right)
  obtain ⟨A,h,rfl⟩ := c.liftSet hq
  have ha := Finset.coe_subset.mpr h
  have mono : ∀ T ⊆ R ∪ B, A.image c.map ⊆ T.image c.map → A ⊆ T := by
    intro T ht inc x hx
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp (inc (Finset.mem_image_of_mem c.map hx))
    rwa [←inj (ht hy) (h hx) e]
  apply no
  rw [Finset.card_image_of_injOn (inj.mono ha)] at card
  refine ⟨A,card,col.imp (mono R Finset.subset_union_left) (mono B Finset.subset_union_right),?_,?_⟩
  · intro p hp mem
    apply ext _ (Finset.mem_image_of_mem c.map hp)
    let V := (A : Set Point) \ {p}
    have inc : c.map '' V ⊆ (↑(A.image c.map) : Set Point) \ {c.map p} := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨Finset.mem_image_of_mem c.map hx.1,fun e => hx.2 (inj (ha hx.1) (ha hp) e)⟩
    apply convexHull_mono inc
    rw [c.hull (A := V) (fun x hx => sub (ha hx.1))]
    exact ⟨p,mem,rfl⟩
  · intro p hp mem
    have t := emp (c.map p) (hp.imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _))
    have hm : c.map p ∈ convexHull ℝ (↑(A.image c.map) : Set Point) := by
      rw [Finset.coe_image,c.hull (ha.trans sub)]
      exact ⟨p,mem,rfl⟩
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp (t hm)
    rwa [←inj (h hy) (Finset.mem_union.mpr hp) e]
end FourHoles.CornerGeometry.Chart
