module
public import HY.Accounts

@[expose] public section
noncomputable section
namespace HenningYeo.Prices.Stationary
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T e f A : Finset α} {E : Finset (Finset α)}
  {x u v : α} {m : α × α}

def hops (V : Finset α) (E : Finset (Finset α)) (T : Finset α) (x : α) :=
  (T ×ˢ (V \ T)).filter fun m => m.1 ≠ x ∧ m.2 ≠ x ∧ m.1 ∈ incoming E T m.2

def fall (m : α × α) (e : Finset α) := m.1 ∈ e ∧ m.2 ∉ e
def rise (m : α × α) (e : Finset α) := m.1 ∉ e ∧ m.2 ∈ e

def eligible (E : Finset (Finset α)) (T : Finset α) (x : α) (e : Finset α) :=
  ((e ∩ lamps E T).erase x).filter fun _ => 1 < mult T e

def departures (E : Finset (Finset α)) (T : Finset α) (x : α) (e : Finset α) :=
  if x ∈ T then red E T e - light (profile E T x)
  else if 1 < mult T e then red E T e else 0

def arrivals (E : Finset (Finset α)) (T : Finset α) (x : α) (e : Finset α) :=
  if x ∈ T then (feeders E T e).card
  else (feeders E T e).card + owner (mult T e) (red E T e) - (incoming E T x).card

theorem hop_mem (a : m ∈ hops V E T x) : m.1 ∈ T ∧ m.2 ∉ T ∧
    m.1 ≠ x ∧ m.2 ≠ x ∧ m.1 ∈ incoming E T m.2 := by
  obtain ⟨p,r⟩ := mem_filter.mp a
  exact ⟨(mem_product.mp p).1,(mem_sdiff.mp (mem_product.mp p).2).2,r⟩

theorem mk_hop (s : State V E T) (a : Light E T u A) (va : v ∈ A) (vu : v ≠ u)
    (ux : u ≠ x) (vx : v ≠ x) : (u,v) ∈ hops V E T x :=
  mem_filter.mpr ⟨mem_product.mpr ⟨a.1,mem_sdiff.mpr
    ⟨(s.five A a.2.1).1 va,a.outside va vu⟩⟩,ux,vx,mem_incoming.mpr ⟨A,a,va⟩⟩

theorem rise_inj (s : State V E T) (he : e ∈ E) :
    Set.InjOn Prod.fst (↑((hops V E T x).filter fun m => rise m e) : Set (α × α)) := by
  rintro ⟨u,v⟩ hv ⟨w,z⟩ hz eq
  change u = w at eq
  subst w
  obtain ⟨hv,n,ve⟩ := mem_filter.mp hv
  obtain ⟨hz,_,ze⟩ := mem_filter.mp hz
  obtain ⟨A,a,va⟩ := mem_incoming.mp (hop_mem hv).2.2.2.2
  obtain ⟨B,b,zb⟩ := mem_incoming.mp (hop_mem hz).2.2.2.2
  have eq := a.unique b
  subst B
  have vz : v = z := by
    by_contra ne
    have eq := common_edge_unique s.lin a.2.1 he ne va ve zb ze
    exact n (eq ▸ a.2.2.1)
  rw [vz]

theorem arrivals_card (s : State V E T) (he : e ∈ star E x) :
    ((hops V E T x).filter fun m => rise m e).card = arrivals E T x e := by
  obtain ⟨he,xe⟩ := mem_filter.mp he
  rw [← card_image_of_injOn (rise_inj s he)]
  have eq : ((hops V E T x).filter fun m => rise m e).image Prod.fst =
      feeders E T e \ incoming E T x := by
    ext u
    constructor
    · intro hu
      obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hu
      obtain ⟨hm,n,ve⟩ := mem_filter.mp hm
      obtain ⟨_,vt,_,vx,inc⟩ := hop_mem hm
      obtain ⟨A,a,va⟩ := mem_incoming.mp inc
      refine mem_sdiff.mpr ⟨mem_feeders.mpr ⟨n,A,v,a,va,ve,vt⟩,fun hin => ?_⟩
      obtain ⟨B,b,xb⟩ := mem_incoming.mp hin
      have eq := a.unique b
      subst B
      have eq := common_edge_unique s.lin a.2.1 he vx va ve xb xe
      exact n (eq ▸ a.2.2.1)
    · intro hu
      obtain ⟨hf,n⟩ := mem_sdiff.mp hu
      obtain ⟨ue,A,v,a,va,ve,vt⟩ := mem_feeders.mp hf
      have vu : v ≠ u := fun eq => vt (eq.symm ▸ a.1)
      have ux : u ≠ x := fun eq => ue (eq.symm ▸ xe)
      have vx : v ≠ x := fun eq => n (mem_incoming.mpr ⟨A,a,eq ▸ va⟩)
      exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mk_hop s a va vu ux vx,ue,ve⟩,rfl⟩
  rw [eq,arrivals]
  split
  · rename_i xt
    have dis : Disjoint (feeders E T e) (incoming E T x) := by
      refine disjoint_left.mpr fun u hf hu => ?_
      obtain ⟨A,a,xa⟩ := mem_incoming.mp hu
      exact (mem_feeders.mp hf).1 (a.2.2.2.1 x xt xa ▸ xe)
    rw [sdiff_eq_self_of_disjoint dis]
  · rename_i xt
    have eq' : feeders E T e ∩ incoming E T x = incoming E T x \ e := by
      ext u
      rw [mem_inter,mem_sdiff]
      refine ⟨fun h => ⟨h.2,(mem_feeders.mp h.1).1⟩,fun h => ?_⟩
      obtain ⟨A,a,xa⟩ := mem_incoming.mp h.1
      exact ⟨mem_feeders.mpr ⟨h.2,A,x,a,xa,xe,xt⟩,h.1⟩
    have t := card_sdiff_add_card_inter (feeders E T e) (incoming E T x)
    rw [eq'] at t
    have t' := card_sdiff_add_card_inter (incoming E T x) e
    rw [owner_eq s.opt he,← incoming_inter s.lin he xe xt]
    omega

theorem eligible_card (s : State V E T) (he : e ∈ star E x) :
    (eligible E T x e).card = departures E T x e := by
  obtain ⟨he,xe⟩ := mem_filter.mp he
  have p := (label_iff.mp (mult_label s.five s.opt he)).1
  unfold eligible departures
  by_cases xt : x ∈ T
  · rw [ite_eq_left xt]
    have er : ((e ∩ lamps E T).erase x).card = red E T e - light (profile E T x) := by
      by_cases lamp : x ∈ lamps E T
      · rw [(s.lit xt).mpr lamp,card_erase_of_mem (mem_inter.mpr ⟨xe,lamp⟩)]
        rfl
      have unlit : light (profile E T x) = 0 := by
        have ne := mt (s.lit xt).mp lamp
        unfold light at *
        split <;> simp_all
      rw [unlit,erase_eq_of_notMem (fun h => lamp (mem_inter.mp h).2),Nat.sub_zero]
      rfl
    rw [← er]
    by_cases big : 1 < mult T e
    · simp [big]
    have emp : (e ∩ lamps E T).erase x = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      obtain ⟨ye,yl⟩ := mem_inter.mp hy
      exact ne ((private_iff xt xe).mp (by omega) y (lamps_sub yl) ye)
    simp [emp]
  · have n : x ∉ e ∩ lamps E T := fun h => xt (lamps_sub (mem_inter.mp h).2)
    rw [ite_eq_right xt,erase_eq_of_notMem n]
    split <;> simp_all [red]

theorem fall_eligible (he : e ∈ E) (hm : m ∈ hops V E T x)
    (d : fall m e) : m.1 ∈ eligible E T x e := by
  obtain ⟨ut,_,ne,_,hin⟩ := hop_mem hm
  obtain ⟨A,a,va⟩ := mem_incoming.mp hin
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_inter.mpr ⟨d.1,mem_lamps.mpr ⟨A,a⟩⟩⟩,?_⟩
  have ea : e ≠ A := fun eq => d.2 (eq.symm ▸ va)
  obtain ⟨w,hw,we⟩ := a.2.2.2.2 _ (mem_erase.mpr ⟨ea,he⟩)
  exact one_lt_card.mpr ⟨w,mem_inter.mpr ⟨we,(mem_erase.mp hw).2⟩,m.1,
    mem_inter.mpr ⟨d.1,ut⟩,(mem_erase.mp hw).1⟩

theorem fall_fiber (s : State V E T) (he : e ∈ star E x) (hu : u ∈ eligible E T x e) :
    (((hops V E T x).filter fun m => fall m e).filter fun m => m.1 = u).card = 4 := by
  obtain ⟨he,xe⟩ := mem_filter.mp he
  obtain ⟨p,big⟩ := mem_filter.mp hu
  obtain ⟨ux,p⟩ := mem_erase.mp p
  obtain ⟨ue,ul⟩ := mem_inter.mp p
  obtain ⟨A,a⟩ := mem_lamps.mp ul
  have ea : e ≠ A := by
    rintro rfl
    have := (private_iff a.1 ue).mpr a.2.2.2.1
    omega
  have eq : (((hops V E T x).filter fun m => fall m e).filter fun m => m.1 = u) =
      (A.erase u).image fun v => (u,v) := by
    ext ⟨w,v⟩
    constructor
    · intro h
      obtain ⟨h,eq⟩ := mem_filter.mp h
      change w = u at eq
      subst w
      obtain ⟨_,vt,_,_,hin⟩ := hop_mem (mem_filter.mp h).1
      obtain ⟨B,b,vb⟩ := mem_incoming.mp hin
      have eq := a.unique b
      subst B
      exact mem_image.mpr ⟨v,mem_erase.mpr ⟨fun eq => vt (eq.symm ▸ a.1),vb⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,eq⟩ := mem_image.mp h
      cases eq
      obtain ⟨zu,za⟩ := mem_erase.mp hz
      have ze : v ∉ e := fun ze => ea (common_edge_unique s.lin he a.2.1 zu ze za ue a.2.2.1)
      have zx : v ≠ x := fun eq => ze (eq.symm ▸ xe)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mk_hop s a za zu ux zx,ue,ze⟩,rfl⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),four_choices s.five a]

theorem departures_card (s : State V E T) (he : e ∈ star E x) :
    ((hops V E T x).filter fun m => fall m e).card = 4 * departures E T x e := by
  rw [← eligible_card s he]
  have mp : (↑((hops V E T x).filter fun m => fall m e) : Set (α × α)).MapsTo
      Prod.fst (eligible E T x e) := by
    intro m hm
    obtain ⟨hm,d⟩ := mem_filter.mp hm
    exact fall_eligible (mem_filter.mp he).1 hm d
  rw [card_eq_sum_card_fiberwise mp]
  rw [sum_congr rfl (g := fun _ => 4) (fun _ hu => fall_fiber s he hu)]
  simp [Nat.mul_comm]

theorem joint_card (s : State V E T) (he : e ∈ star E x) (hf : f ∈ star E x) :
    (((hops V E T x).filter fun m => fall m e).filter fun m => rise m f).card ≤
      departures E T x e := by
  rw [← eligible_card s he]
  let S := ((hops V E T x).filter fun m => fall m e).filter fun m => rise m f
  have inj : Set.InjOn Prod.fst (S : Set (α × α)) := by
    apply (rise_inj s (mem_filter.mp hf).1 (x := x)).mono
    intro m hm
    obtain ⟨h,d⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,d⟩
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro u hu
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
  obtain ⟨hm,d⟩ := mem_filter.mp (mem_filter.mp hm).1
  exact fall_eligible (mem_filter.mp he).1 hm d

end HenningYeo.Prices.Stationary
