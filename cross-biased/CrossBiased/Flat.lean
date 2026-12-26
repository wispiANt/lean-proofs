module

public import CrossBiased.Height

@[expose] public section

open Finset
open scoped Classical
namespace CrossBiased
variable {n d t : ℕ} {p q : ℝ} {A B : Family n} {S x y : Point n}
    {e : Fin d ↪ Fin n} {f : Heights d}

def Good (i : Fin n) (A : Family n) :=
  ∀ x ∈ A, i ∉ x → ∀ j ∈ x, insert i (x.erase j) ∈ A

noncomputable def largest (A B : Family n) : Point n :=
  univ.filter fun i => Good i A ∧ Good i B

theorem largest_core (A B : Family n) :
    Core (largest A B) A ∧ Core (largest A B) B :=
  ⟨fun _ hx _ hi => (mem_filter.mp hi).2.1 _ hx,
   fun _ hx _ hi => (mem_filter.mp hi).2.2 _ hx⟩

theorem largest_card (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (ha : Shifted A) (hb : Shifted B) : t ≤ (largest A B).card := by
  obtain ⟨S,hs,ht⟩ := initial_exists hd.2.1
  have h₁ := first_core hd hw ha hs ht.le
  have h₂ := first_core hd.symm (wins_symm hw) hb hs ht.le
  rw [← ht]
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,fun _ hx => h₁ _ hx i hi,
    fun _ hx => h₂ _ hx i hi⟩)

theorem wins_nonempty (hd : Domain n t p q) (hw : Wins t p q (A,B)) : A.Nonempty := by
  by_contra! h
  have := wins_pos hd hw
  simp [score,h,mu] at this

theorem core_active (hd : Domain n t p q) (hw : Wins t p q (A,B)) (hs : Core S A) :
    S ⊆ active (A,B) := by
  obtain ⟨x,hx⟩ := wins_nonempty hd hw
  obtain ⟨y,hy⟩ := wins_nonempty hd.symm (wins_symm hw)
  intro i hi
  by_contra h
  have no (z : Point n) : z ∈ A ↔ insert i z ∈ A := by
    by_contra hn
    exact h (mem_filter.mpr ⟨mem_univ _,z,fun e => hn e.1⟩)
  have rem (z : Point n) (hz : z ∈ A) : z.erase i ∈ A := by
    by_cases e : i ∈ z
    · rwa [no,insert_erase e]
    · rwa [erase_eq_of_notMem e]
  obtain ⟨z,hz,hl⟩ := exists_min_image A card ⟨x,hx⟩
  have hiz : i ∉ z := by
    intro he
    have := hl _ (rem _ hz)
    have := card_erase_add_one he
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (hd.1.trans ((hw.1 z hz y hy).trans
    (card_le_card inter_subset_left)))
  have h' := (no _).mpr (hs z hz i hi hiz j hj)
  have := hl _ h'
  have := card_erase_add_one hj
  omega

theorem no_tail (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hs : Core S A) (hu : active (A,B) ⊆ S) : Block t (A,B) := by
  let e : Fin 0 ↪ Fin n := Function.Embedding.ofIsEmpty
  let f := height t S e B (wins_nonempty hd.symm (wins_symm hw))
  have he : (A,B) = layout t S e f := height_representation hd hw hs _
    (fun j => Fin.elim0 j) (hu.trans (subset_union_left))
  have tr (X : Point 0) : X = ∅ := by ext i; exact Fin.elim0 i
  have h₁ (x : Point n) : x ∈ A ↔ (S.card : ℤ) - f ∅ ≤ (x ∩ S).card := by
    change x ∈ (A,B).1 ↔ _
    rw [he]
    simp only [layout,mem_filter,mem_univ,true_and,tr (traceOn e x)]
  have h₂ (y : Point n) : y ∈ B ↔ (t : ℤ) + f ∅ ≤ (y ∩ S).card := by
    change y ∈ (A,B).2 ↔ _
    rw [he]
    simp only [layout,mem_filter,mem_univ,true_and,tr (traceOn e y)ᶜ]
  obtain ⟨x,hx⟩ := wins_nonempty hd hw
  obtain ⟨y,hy⟩ := wins_nonempty hd.symm (wins_symm hw)
  have ha := (h₁ x).mp hx
  have hb := (h₂ y).mp hy
  have h₃ := card_le_card (show x ∩ S ⊆ S from inter_subset_right)
  have h₄ := card_le_card (show y ∩ S ⊆ S from inter_subset_right)
  refine ⟨S,(f ∅).toNat,((S.card : ℤ)-t-f ∅).toNat,by omega,Prod.ext ?_ ?_⟩
  · ext z
    change z ∈ A ↔ z ∈ row S _
    rw [h₁]
    simp only [row,mem_filter,mem_univ,true_and,card_sdiff]
    omega
  · ext z
    change z ∈ B ↔ z ∈ row S _
    rw [h₂]
    simp only [row,mem_filter,mem_univ,true_and,card_sdiff]
    omega

theorem core_exchange (ht : 1 ≤ t) (he : ∀ i, e i ∉ S) (a : Fin d) (ha : a.val = 0)
    (hf : Edges f) (hn : ¬ ∃ Z, Recorded t S.card f Z)
    (hx : e a ∉ x) {j : Fin n} (hj : j ∈ x) (hs : j ∈ S) :
    let z := insert (e a) (x.erase j)
    (x ∈ (layout t S e f).1 → z ∈ (layout t S e f).1) ∧
    (x ∈ (layout t S e f).2 → z ∈ (layout t S e f).2) := by
  intro z
  have hcard : (z ∩ S).card + 1 = (x ∩ S).card := by
    rw [show z = insert (e a) (x.erase j) from rfl,
      insert_inter_of_notMem (he a),erase_inter]
    exact card_erase_add_one (mem_inter.mpr ⟨hj,hs⟩)
  have htr : traceOn e z = insert a (traceOn e x) := by
    ext i
    have hij : e i ≠ j := fun h => he i (h.symm ▸ hs)
    simp [traceOn,z,hij]
  have hmem : a ∉ traceOn e x := by simp [traceOn,hx]
  have hmem' : a ∉ (traceOn e z)ᶜ := by simp [htr]
  have htr' : (traceOn e x)ᶜ = insert a (traceOn e z)ᶜ := by
    ext i
    by_cases hi : i = a
    · subst i; simp [hmem]
    · simp [htr,hi]
  have bound := card_le_card (show x ∩ S ⊆ S from inter_subset_right)
  have alt (Z : Point d) (h : a ∉ Z) :
      f Z + 1 = f (insert a Z) ∨ f Z ≤ -(t : ℤ) ∨ (S.card : ℤ) ≤ f Z := by
    have := hf Z a h
    by_contra! h'
    exact hn ⟨Z,a,ha,h,by omega,by omega,by omega⟩
  simp only [layout,mem_filter,mem_univ,true_and]
  constructor
  · rw [htr]
    have := alt _ hmem
    have := hf _ _ hmem
    omega
  · rw [htr']
    have := alt _ hmem'
    have := hf _ _ hmem'
    omega

theorem first_flat (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (ha : Shifted A) (hb : Shifted B) (hs : S = largest A B)
    (he : univ.map e = active (A,B) \ S) (ho : StrictMono e)
    (hR : (A,B) = layout t S e f) (hf : Edges f) (a : Fin d) (ha' : a.val = 0) :
    ∃ Z, Recorded t S.card f Z := by
  by_contra hn
  have hm (b : Fin d) : e b ∈ active (A,B) \ S := by
    rw [← he]
    exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
  have hout (b : Fin d) := (mem_sdiff.mp (hm b)).2
  apply hout a
  rw [hs]
  have aux (x : Point n) (hx : e a ∉ x) (j : Fin n) (hj : j ∈ x) :
      (x ∈ A → insert (e a) (x.erase j) ∈ A) ∧
      (x ∈ B → insert (e a) (x.erase j) ∈ B) := by
    by_cases h : j ∈ S
    · have k := core_exchange hd.1 hout a ha' hf hn hx hj h
      dsimp only at k
      rwa [← hR] at k
    by_cases h' : j ∈ active (A,B)
    · obtain ⟨b,_,rfl⟩ := mem_map.mp (he.symm ▸ (mem_sdiff.mpr ⟨h',h⟩) :
        j ∈ univ.map e)
      have hne : a ≠ b := fun h => hx (h.symm ▸ hj)
      have hlt := ho (show a < b by omega)
      exact ⟨fun hm => ha x hm _ _ hlt hx hj,fun hm => hb x hm _ _ hlt hx hj⟩
    have h₁ : (x.erase j ∈ A ↔ x ∈ A) ∧ (x.erase j ∈ B ↔ x ∈ B) := by
      by_contra he'
      exact h' (mem_filter.mpr ⟨mem_univ _,x.erase j,by simpa [insert_erase hj] using he'⟩)
    exact ⟨fun h => wins_increasing hd hw _ (h₁.1.mpr h) _ (subset_insert _ _),
      fun h => wins_increasing hd.symm (wins_symm hw) _ (h₁.2.mpr h) _ (subset_insert _ _)⟩
  exact mem_filter.mpr ⟨mem_univ _,fun x h hx j hj => (aux x hx j hj).1 h,
    fun x h hx j hj => (aux x hx j hj).2 h⟩
end CrossBiased

namespace CrossBiased
open Finset
variable {n t : ℕ} {p q : ℝ} {A B : Family n}

/-- Data before the numerical exclusions of the flat-edge and mean arguments. -/
structure Representation (t : ℕ) (R : Rows n) where
  S : Point n
  d : ℕ
  e : Fin d ↪ Fin n
  f : Heights d
  coreA : Core S R.1
  coreB : Core S R.2
  core_size : t ≤ S.card
  support : S.card + d = (active R).card
  tail : univ.map e = active R \ S
  outside : ∀ i, e i ∉ S
  ordered : StrictMono e
  rows : R = layout t S e f
  lower : -(t : ℤ) ≤ f ∅
  upper : ∀ X, f X ≤ S.card
  edges : Edges f
  earlier : ∀ X u v, u < v → u ∉ X → v ∈ X → f X ≤ f (insert u (X.erase v))
  flat : ∃ Z, Recorded t S.card f Z

theorem represent_nonblock (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (ha : Shifted A) (hb : Shifted B) (hn : ¬ Block t (A,B)) :
    Nonempty (Representation t (A,B)) := by
  let S := largest A B
  let T := active (A,B) \ S
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have hc : Core S A := (largest_core A B).1
  have hs := core_active hd hw hc
  have he : univ.map e = T := map_orderEmbOfFin_univ T rfl
  have ho : StrictMono e := (T.orderEmbOfFin rfl).strictMono
  have hout (i) : e i ∉ S := (mem_sdiff.mp (T.orderEmbOfFin_mem rfl i)).2
  have ht : 0 < T.card := by
    by_contra! h
    exact hn (no_tail hd hw hc (sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (show T.card = 0 by omega))))
  have hB := wins_nonempty hd.symm (wins_symm hw)
  let f := height t S e B hB
  have hR : (A,B) = layout t S e f := height_representation hd hw hc hB hout
    (by rw [he]; exact (union_sdiff_of_subset hs).symm.subset)
  have hf := height_edges t S e hB
  refine ⟨⟨S,T.card,e,f,hc,(largest_core A B).2,largest_card hd hw ha hb,?_,he,hout,ho,hR,?_,?_,hf,
    height_shift hB hb ho hout,first_flat hd hw ha hb rfl he ho hR hf ⟨0,ht⟩ rfl⟩⟩
  · exact (Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card hs)
  · apply height_le_iff.mpr
    exact ⟨by omega,fun _ _ => by omega⟩
  · intro X
    exact min_le_left _ _

theorem Representation.seed {R : Rows n} (r : Representation t R)
    (h : Allowed n t r.S.card p q r.f) :
    Seed t p q (score p q R) R ∧ score p q R ∈ table n t p q := by
  have he : extra t r.S.card p q r.f = score p q R :=
    (layout_score t p q r.S r.e r.outside r.f).symm.trans (congrArg (score p q) r.rows.symm)
  exact ⟨.inr ⟨_,_,_,r.S,r.e,h,he,rfl,r.outside,r.rows⟩,.inr ⟨_,_,_,h,he⟩⟩
end CrossBiased

namespace CrossBiased
open Finset
variable {n t : ℕ} {R : Rows n}

theorem Representation.two_tail (r : Representation t R) : 2 ≤ r.d := by
  obtain ⟨Z,a,ha,hz,he,_⟩ := r.flat
  by_contra! hd
  have uniq (i : Fin r.d) : i = a := by omega
  have alt (X : Point r.d) : X = Z ∨ X = insert a Z := by
    by_cases h : a ∈ X
    · right
      ext i
      rw [uniq i]
      simp [h]
    · left
      ext i
      rw [uniq i]
      simp [h,hz]
  have const (X : Point r.d) : r.f X = r.f Z := by
    rcases alt X with e|e
    · rw [e]
    · exact (congrArg r.f e).trans he.symm
  have hm : r.e a ∈ univ.map r.e := mem_map.mpr ⟨_,mem_univ a,rfl⟩
  rw [r.tail] at hm
  obtain ⟨x,hx⟩ := (mem_filter.mp (mem_sdiff.mp hm).1).2
  apply hx
  rw [congrArg Prod.fst r.rows,congrArg Prod.snd r.rows]
  simp only [layout,mem_filter,mem_univ,true_and,insert_inter_of_notMem (r.outside a),
    const,iff_self,and_self]

theorem near_top_block {p q : ℝ} (hd : Domain n t p q) (hn : n < t+2) :
    ∃ w, IsGreatest (blocks n t p q) w ∧ IsGreatest (products n t p q) w ∧
      ∀ T : Rows n, Wins t p q T ↔ Block t T ∧ score p q T = w := by
  by_cases ht : t = 1
  · subst t
    exact ⟨_,star_maximum hd⟩
  apply block_of_shifted hd (by have := hd.1; omega)
  rintro ⟨A,B⟩ ha hb hw
  by_contra h
  obtain ⟨r⟩ := represent_nonblock hd hw ha hb h
  have := r.core_size
  have := r.two_tail
  have := r.support
  have := card_finset_fin_le (active (A,B))
  omega
end CrossBiased
