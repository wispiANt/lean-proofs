module
public import Ekns.Orbit

@[expose] public section
namespace EKNS
open Finset
variable {k : ℕ} {a b : Fin k} {x : Word 8 k}

def retained (a : Fin k) := keep.biUnion fun s => cell a a s ∅
def added (a b : Fin k) := univ.biUnion fun i => cell a b (D i) (E i)
def trade (a b : Fin k) := retained a ∪ added a b

theorem mem_retained : x ∈ retained a ↔ supp a x ∈ keep := by
  simp [retained,mem_cell (.inl rfl)]

theorem mem_added (ab : a ≠ b) : x ∈ added a b ↔
    ∃ i, supp a x = D i ∧ ∀ j ∈ E i, x j = b := by
  simp only [added,mem_biUnion,mem_univ,true_and]
  exact exists_congr fun i => mem_cell (.inr ⟨ab,DE_dis i⟩)

theorem kept_count (a : Fin k) :
    (retained a).card = ∑ s ∈ keep, weight (k-1) s := by
  unfold retained
  rw [card_biUnion]
  · simp [cell_card,weight]
  intro s _ t _ ne
  exact disjoint_left.mpr fun x h g => ne
    (((mem_cell (.inl rfl)).mp h).1.symm.trans ((mem_cell (.inl rfl)).mp g).1)

theorem add_count (ab : a ≠ b) : (added a b).card = 8*(k-1)^3 := by
  unfold added
  rw [card_biUnion]
  · simp [cell_card,DE_size,I]
  intro i _ j _ ne
  exact disjoint_left.mpr fun x h g => ne (D_inj
    (((mem_cell (.inr ⟨ab,DE_dis i⟩)).mp h).1.symm.trans
      ((mem_cell (.inr ⟨ab,DE_dis j⟩)).mp g).1))

theorem trade_count (ab : a ≠ b) : (trade a b).card = L (k-1) := by
  let q := k-1
  have dis : Disjoint (retained a) (added a b) := by
    apply disjoint_left.mpr
    intro x h g
    have low := keep_size _ (mem_retained.mp h)
    obtain ⟨i,eq,_⟩ := (mem_added ab).mp g
    rw [eq,D_size] at low
    omega
  have sub : deleted ⊆ fours ∪ high :=
    fun s hs => mem_union_right _ (mem_high.mpr (del_size s hs).ge)
  have sep : Disjoint fours high := by
    apply disjoint_left.mpr
    intro s hs h
    have := four_size s hs
    have := mem_high.mp h
    omega
  have gone : ∑ s ∈ deleted, weight q s = 8*q^3 := calc
    _ = ∑ _s ∈ deleted, q^3 := sum_congr rfl fun s hs => by simp [weight,del_size s hs]
    _ = _ := by simp [del_card]
  have mid : ∑ s ∈ fours, weight q s = 24*q^4 := calc
    _ = ∑ _s ∈ fours, q^4 := sum_congr rfl fun s hs => by simp [weight,four_size s hs]
    _ = _ := by simp [four_card]
  rw [trade,card_union_of_disjoint dis,kept_count,add_count ab,← gone,keep,
    sum_sdiff sub,sum_union sep,mid,formula]

theorem trade_meet (ab : a ≠ b) (x) (hx : x ∈ trade a b) (y) (hy : y ∈ trade a b) :
    ∃ i, x i = y i := by
  have agree {i} (h : i ∈ supp a x) (g : i ∈ supp a y) : ∃ i, x i = y i :=
    ⟨i,(mem_supp.mp h).trans (mem_supp.mp g).symm⟩
  simp only [trade,mem_union,mem_retained,mem_added ab] at hx hy
  rcases hx with h|⟨i,h,hb⟩ <;> rcases hy with g|⟨j,g,gb⟩
  · obtain ⟨l,u,v⟩ := keep_meet _ h _ g
    exact agree u v
  · obtain ⟨l,u,v⟩ := keep_D _ h j
    exact agree u (g.symm ▸ v)
  · obtain ⟨l,u,v⟩ := keep_D _ g i
    exact agree (h.symm ▸ v) u
  rcases added_meet i j with ⟨l,u,v⟩|⟨l,u,v⟩
  · exact agree (i := l) (h.symm ▸ u) (g.symm ▸ v)
  exact ⟨l,(hb _ u).trans (gb _ v).symm⟩

theorem trade_shift (ab : a ≠ b) (hx : x ∈ trade a b) (r : I) :
    x ∘ (Equiv.addRight r).symm ∈ trade a b := by
  have eq : supp a (x ∘ (Equiv.addRight r).symm) = shift r (supp a x) := by
    ext
    simp [shift,mem_map_equiv]
  simp only [trade,mem_union,mem_retained,mem_added ab,eq] at hx ⊢
  rcases hx with h|⟨i,h,hb⟩
  · exact .inl (keep_shift _ _ h)
  right
  refine ⟨i+r,by rw [h,D,D,shift_shift],?_⟩
  intro j hj
  rw [E,← shift_shift] at hj
  exact hb _ (mem_map_equiv.mp hj)

theorem trade_valid (ab : a ≠ b) : Admissible (trade a b) := by
  refine ⟨trade_meet ab,?_⟩
  intro i j
  refine ⟨(Equiv.addRight (i-j)).symm, by exact (show ∀ i j : I, (Equiv.addRight (i-j)).symm i = j by decide +kernel) i j, fun x => ⟨fun hx => trade_shift ab hx _,?_⟩⟩
  intro h
  have hh := trade_shift ab h (j-i)
  have eq : (x ∘ (Equiv.addRight (i-j)).symm) ∘ (Equiv.addRight (j-i)).symm = x := by
    funext l
    exact congrArg x ((show ∀ i j l : I, (Equiv.addRight (i-j)).symm ((Equiv.addRight (j-i)).symm l) = l by decide +kernel) i j l)
  rwa [eq] at hh
