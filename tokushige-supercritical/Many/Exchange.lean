module

public import Many.Partition

@[expose] public section

open Finset
namespace EF
variable {n r d : ℕ} {A : Family n} {X Z : PointSet n}

structure Tight (r d : ℕ) (A : Family n) : Prop where
  hn : n = r*d
  hr : 3 ≤ r
  hd : 2 ≤ d
  safe : safeO r A
  high : (n-1).choose d ≤ (rank A d).card

namespace Tight
lemma room (h : Tight r d A) : 3*d ≤ n :=
  (Nat.mul_le_mul_right d h.hr).trans h.hn.ge

lemma exactHits (h : Tight r d A) {B : Family n} (hb : Partition r d B) :
    (rank A d).card = (n-1).choose d ∧ (A ∩ B).card ≥ r-1 :=
  hits h.safe hb h.hn (by have := h.hd;omega) (by have := h.hr;omega) h.high

lemma completion (h : Tight r d A) (hx : X.card = d) (hz : Z.card = d)
    (hdj : Disjoint X Z) (miss : X ∉ A) :
    Z ∈ A ∧ ∀ Y W : PointSet n, X ∪ Z ⊆ Y ∪ W → Y ∈ A → W ∉ A := by
  have hr := h.hr
  have hd := h.hd
  have he : (X ∪ Z)ᶜ.card = (r-2)*d := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hdj,hx,hz,Nat.sub_mul,h.hn]
    omega
  obtain ⟨B,hb,bl,cov⟩ := tile d (r-2) _ he
  have cover (Y W : PointSet n) (sub : X ∪ Z ⊆ Y ∪ W) :
      covers (insert Y (insert W B)) := by
    intro x
    by_cases hx : x ∈ X ∪ Z
    · rcases mem_union.mp (sub hx) with hy|hw
      · exact ⟨Y,by simp,hy⟩
      exact ⟨W,by simp,hw⟩
    obtain ⟨U,hu,hx⟩ := cov x (mem_compl.mpr hx)
    exact ⟨U,by simp [hu],hx⟩
  have count (Y W : PointSet n) : (insert Y (insert W B)).card ≤ r := by
    have := card_insert_le Y (insert W B)
    have := card_insert_le W B
    omega
  have part : Partition r d (insert X (insert Z B)) := by
    refine ⟨count _ _,?_,cover _ _ Subset.rfl⟩
    intro Y hy
    simp only [mem_insert] at hy
    rcases hy with rfl|rfl|hY
    · exact hx
    · exact hz
    exact (bl _ hY).1
  have enough := (h.exactHits part).2
  have sub : A ∩ insert X (insert Z B) ⊆ insert Z B := by
    intro U hu
    obtain ⟨ha,hu⟩ := mem_inter.mp hu
    exact (mem_insert.mp hu).resolve_left (fun e => miss (e ▸ ha))
  have eq := eq_of_subset_of_card_le sub (by have := card_insert_le Z B; omega)
  have all : insert Z B ⊆ A := eq ▸ inter_subset_left
  refine ⟨all (by simp),?_⟩
  intro Y W s hy hw
  apply h.safe _ _ (count Y W) (cover Y W s)
  exact insert_subset hy (insert_subset hw ((subset_insert _ _).trans all))

lemma edge (h : Tight r d A) :
    ∃ (U : PointSet n) (x y : Fin n), U.card = d-1 ∧ x ∉ U ∧ y ∉ U ∧ x ≠ y ∧
      insert x U ∉ A ∧ insert y U ∈ A := by
  have hd := h.hd
  have hr := h.hr
  have room := h.room
  have pos : 0 < (rank A d).card := (Nat.choose_pos (by omega : d ≤ n-1)).trans_le h.high
  obtain ⟨P,hp⟩ := card_pos.mp pos
  obtain ⟨hp,hpc⟩ := mem_filter.mp hp
  let holes := (univ : PointSet n).powersetCard d \ A
  have he : holes.Nonempty := by
    obtain ⟨B,hb,bl,cov⟩ := tile d r (univ : PointSet n) (by simpa using h.hn)
    by_contra hn
    apply h.safe B _ hb (fun x => cov x (mem_univ _))
    intro Y hy
    exact by_contra fun ha => hn ⟨Y,mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,(bl Y hy).1⟩,ha⟩⟩
  obtain ⟨X,hx,minimal⟩ := exists_min_image holes (fun X => (X \ P).card) he
  obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
  have xc := (mem_powersetCard.mp hx).2
  have ne : X ≠ P := by rintro rfl; contradiction
  obtain ⟨x,hx,hxp⟩ := not_subset.mp (show ¬ X ⊆ P from
    fun s => ne (eq_of_subset_of_card_le s (by omega)))
  obtain ⟨y,hy,hyx⟩ := not_subset.mp (show ¬ P ⊆ X from
    fun s => ne (eq_of_subset_of_card_le s (by omega)).symm)
  have cy : y ∉ X.erase x := fun a => hyx (mem_of_mem_erase a)
  refine ⟨X.erase x,x,y,by rw [card_erase_of_mem hx,xc],notMem_erase _ _,cy,
    fun e => hxp (e.symm ▸ hy),by rwa [insert_erase hx],?_⟩
  by_contra ha
  have hc : (insert y (X.erase x)).card = d := by
    rw [card_insert_of_notMem cy,card_erase_of_mem hx];omega
  have le := minimal _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,ha⟩)
  apply le.not_gt
  apply card_lt_card
  refine ⟨?_,fun s => ?_⟩
  · intro a h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp hm).resolve_left
      (fun e => hn (e.symm ▸ hy))),hn⟩
  have hmem := (mem_sdiff.mp (s (mem_sdiff.mpr ⟨hx,hxp⟩))).1
  simp only [mem_insert,notMem_erase,or_false] at hmem
  exact hyx (hmem ▸ hx)

lemma propagate (h : Tight r d A) {U V : PointSet n} {x y : Fin n}
    (hu : U.card = d-1) (hv : V.card = d-1) (hx : x ∉ U) (hy : y ∉ U)
    (vx : x ∉ V) (vy : y ∉ V) (hne : x ≠ y) (hdj : Disjoint U V)
    (miss : insert x U ∉ A) (yes : insert y U ∈ A) :
    insert x V ∉ A ∧ insert y V ∈ A := by
  have hd := h.hd
  have dj : Disjoint (insert x U) (insert y V) := by
    simp [disjoint_insert_left,disjoint_insert_right,hne.symm,vx,hy,hdj]
  obtain ⟨a,b⟩ := h.completion (by rw [card_insert_of_notMem hx];omega)
    (by rw [card_insert_of_notMem vy];omega) dj miss
  exact ⟨b (insert y U) (insert x V) (by intro z hz; simp at hz ⊢; tauto) yes,a⟩

lemma star (h : Tight r d A) :
    ∃ x : Fin n, rank A d = ({x}ᶜ : PointSet n).powersetCard d := by
  obtain ⟨U,x,y,hu,hx,hy,hne,miss,yes⟩ := h.edge
  have room := h.room
  have hd := h.hd
  have through (D : PointSet n) (hc : D.card = d) (dx : x ∈ D) (dy : y ∉ D) : D ∉ A := by
    obtain ⟨V,hv,cv⟩ := exists_subset_card_eq
      (show d-1 ≤ (insert y (U ∪ D))ᶜ.card by
        rw [card_compl,Fintype.card_fin]
        have := card_insert_le y (U ∪ D)
        have := card_union_le U D
        omega)
    have avoid (a) (ha : a ∈ V) : a ≠ y ∧ a ∉ U ∧ a ∉ D := by
      simpa using hv ha
    have vx : x ∉ V := fun h => (avoid x h).2.2 dx
    have vy : y ∉ V := fun h => (avoid y h).1 rfl
    have e := h.propagate hu cv hx hy vx vy hne (disjoint_left.mpr fun a hu hv =>
      (avoid a hv).2.1 hu) miss yes
    have f := h.propagate cv (show (D.erase x).card = d-1 by rw [card_erase_of_mem dx,hc])
      vx vy (notMem_erase _ _) (fun hy => dy (mem_of_mem_erase hy)) hne
      (disjoint_left.mpr fun a hv ha => (avoid a hv).2.2 (mem_of_mem_erase ha)) e.1 e.2
    simpa [insert_erase dx] using f.1
  refine ⟨x,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro C hc
    obtain ⟨hc,cc⟩ := mem_powersetCard.mp hc
    have cx : x ∉ C := fun hx => mem_compl.mp (hc hx) (mem_singleton_self x)
    refine mem_filter.mpr ⟨?_,cc⟩
    obtain ⟨V,hv,cv⟩ := exists_subset_card_eq
      (show d-1 ≤ (insert x (insert y C))ᶜ.card by
        rw [card_compl,Fintype.card_fin]
        have := card_insert_le x (insert y C)
        have := card_insert_le y C
        omega)
    have avoid (a) (ha : a ∈ V) : a ≠ x ∧ a ≠ y ∧ a ∉ C := by simpa using hv ha
    have vx : x ∉ V := fun h => (avoid x h).1 rfl
    have vy : y ∉ V := fun h => (avoid y h).2.1 rfl
    have dc : (insert x V).card = d := by rw [card_insert_of_notMem vx,cv]; omega
    exact (h.completion dc cc (by
      rw [disjoint_insert_left]
      exact ⟨cx,disjoint_left.mpr fun a ha => (avoid a ha).2.2⟩)
      (through _ dc (by simp) (by simp [Ne.symm hne,vy]))).1
  · obtain ⟨B,hb,bl,cov⟩ := tile d r (univ : PointSet n) (by simpa using h.hn)
    have b : Partition r d B := ⟨hb,fun Y hy => (bl Y hy).1,fun z => cov z (mem_univ _)⟩
    rw [(h.exactHits b).1]
    simp [card_compl]

end Tight
end EF
