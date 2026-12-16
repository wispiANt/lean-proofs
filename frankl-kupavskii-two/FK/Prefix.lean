module

public import FK.Basic
public import EMC.Induction

@[expose] public section

open Finset UniformEMC
namespace FK.Finite

variable {n : ℕ} {F : Finset (Finset (Fin n))} {X Y Z : Finset (Fin n)}

def «prefix» (X : Finset (Fin n)) (t : ℕ) := (X.filter fun a => a.val ≤ t).card

private theorem earlier {j : Fin n} (hj : j ∈ X) (nj : j ∉ Y)
    (hp : «prefix» X j.val ≤ «prefix» Y j.val) : ∃ i ∈ Y, i ∉ X ∧ i < j := by
  by_contra! no
  apply hp.not_gt
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩,
    fun h => nj (mem_filter.mp h).1⟩
  intro i hi
  obtain ⟨iy,le⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨by
    by_contra ni
    have eq : j = i := le_antisymm (no i iy ni) le
    exact nj (eq ▸ iy),le⟩

theorem prefix_ext (hp : ∀ t < n, «prefix» X t = «prefix» Y t) : X = Y := by
  suffices ∀ A B : Finset (Fin n), (∀ t < n, «prefix» A t = «prefix» B t) → A ⊆ B from
    Subset.antisymm (this X Y hp) (this Y X fun t ht => (hp t ht).symm)
  intro A B eq
  by_contra ns
  obtain ⟨j,ja,jb⟩ := not_subset.mp ns
  obtain ⟨b,hb,mb⟩ := exists_min_image (A \ B) id ⟨j,mem_sdiff.mpr ⟨ja,jb⟩⟩
  obtain ⟨ba,nb⟩ := mem_sdiff.mp hb
  obtain ⟨i,ib,ia,lt⟩ := earlier ba nb (eq b.val b.isLt).le
  obtain ⟨a,aa,ab,lt'⟩ := earlier ib ia (eq i.val i.isLt).ge
  exact (lt'.trans lt).not_ge (mb a (mem_sdiff.mpr ⟨aa,ab⟩))

private theorem prefix_move {i j : Fin n} (ij : i < j) (hj : j ∈ X) (hi : i ∉ X) (t : ℕ) :
    «prefix» (insert i (X.erase j)) t =
      «prefix» X t + if i.val ≤ t ∧ t < j.val then 1 else 0 := by
  unfold «prefix»
  let A := X.filter fun a => a.val ≤ t
  have ni : i ∉ A.erase j := fun h => hi (mem_filter.mp (mem_of_mem_erase h)).1
  rw [filter_insert,filter_erase]
  change (if i.val ≤ t then insert i (A.erase j) else A.erase j).card = A.card + _
  by_cases h : j.val ≤ t
  · have ja : j ∈ A := mem_filter.mpr ⟨hj,h⟩
    rw [ite_eq_left (show i.val ≤ t by omega),card_insert_of_notMem ni,
      card_erase_add_one ja, ite_eq_right (by omega),Nat.add_zero]
  · have ja : j ∉ A := fun a => h (mem_filter.mp a).2
    rw [erase_eq_of_notMem ja] at ni ⊢
    by_cases l : i.val ≤ t
    · rw [ite_eq_left l,card_insert_of_notMem ni,ite_eq_left (by omega)]
    · simp [l]

theorem down (hs : Shifted F) (hx : X ∈ F) (hc : X.card = Y.card)
    (hp : ∀ t < n, «prefix» X t ≤ «prefix» Y t) : Y ∈ F := by
  induction hw : ∑ x ∈ X, x.val using Nat.strong_induction_on generalizing X with
  | _ w ih =>
    subst hw
    by_cases sub : X ⊆ Y
    · rwa [← eq_of_subset_of_card_le sub hc.ge]
    obtain ⟨a,ax,ay⟩ := not_subset.mp sub
    obtain ⟨j,hj,mj⟩ := exists_min_image (X \ Y) id ⟨a,mem_sdiff.mpr ⟨ax,ay⟩⟩
    obtain ⟨jx,jy⟩ := mem_sdiff.mp hj
    obtain ⟨i,iy,ix,ij⟩ := earlier jx jy (hp j.val j.isLt)
    have e : shiftSet i j X = insert i (X.erase j) := ite_eq_left ⟨jx,ix⟩
    refine ih _ (sum_shiftSet_lt ij jx ix) (e.symm ▸ hs X hx i j ij jx ix)
      ((card_shiftSet i j X).trans hc) ?_ rfl
    intro t ht
    rw [e,prefix_move ij jx ix]
    split
    · next h =>
        apply card_lt_card
        refine (ssubset_iff_of_subset ?_).mpr ⟨i,mem_filter.mpr ⟨iy,h.1⟩,
          fun z => ix (mem_filter.mp z).1⟩
        intro a ha
        obtain ⟨ax',le⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨by
          by_contra ay'
          have ja : j ≤ a := mj a (mem_sdiff.mpr ⟨ax',ay'⟩)
          omega,le⟩
    · exact hp t ht

private def before (X : Finset (Fin n)) (u : ℕ) := (X.filter fun a => a.val < u).card

private theorem before_succ (X : Finset (Fin n)) (u : ℕ) : before X (u+1) = «prefix» X u := by
  simp [before,«prefix»]

private theorem before_le (X : Finset (Fin n)) (u : ℕ) : before X u ≤ «prefix» X u := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ((mem_filter.mp hi).imp_right le_of_lt)

private theorem before_lt {j : Fin n} (hj : j ∈ X) : before X j.val < «prefix» X j.val := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩,
    by simp⟩
  intro i hi
  exact mem_filter.mpr ((mem_filter.mp hi).imp_right le_of_lt)

/-- Trace the spare slot backwards through a run of occupied points. -/
private theorem gap (u : ℕ) (hu : u ≤ n)
    (slack : before X u + before Y u + before Z u < u) :
    ∃ i : Fin n, i ∉ X ∧ i.val < u ∧
      ∀ t, i.val ≤ t → t < u → «prefix» X t + «prefix» Y t + «prefix» Z t < t+1 := by
  induction u with
  | zero => omega
  | succ u ih =>
    simp only [before_succ] at slack
    let a : Fin n := ⟨u,hu⟩
    by_cases ha : a ∈ X
    · have lt : before X u < «prefix» X u := before_lt ha
      have ly := before_le Y u
      have lz := before_le Z u
      obtain ⟨i,hi,iu,prev⟩ := ih (by omega) (by omega)
      refine ⟨i,hi,by omega,?_⟩
      intro t it tu
      by_cases h : t < u
      · exact prev t it h
      · obtain rfl : t = u := by omega
        exact slack
    · refine ⟨a,ha,Nat.lt_succ_self _,?_⟩
      intro t it tu
      change u ≤ t at it
      obtain rfl : t = u := by omega
      exact slack

private def Fits (X Y Z : Finset (Fin n)) : Prop :=
  ∀ t < n, «prefix» X t + «prefix» Y t + «prefix» Z t ≤ t+1

private def cost (X : Finset (Fin n)) := ∑ x ∈ X, x.val

private theorem improve (hs : Shifted F) (hx : X ∈ F) (hit : ¬ Disjoint X Y)
    (fit : Fits X Y Z) : ∃ A ∈ F, cost A < cost X ∧ Fits A Y Z := by
  obtain ⟨j,jx,jy⟩ := not_disjoint_iff.mp hit
  have lx := before_lt jx
  have ly := before_lt jy
  have lz := before_le Z j.val
  have b := fit j.val j.isLt
  obtain ⟨i,ix,ij,slack⟩ := gap (X := X) (Y := Y) (Z := Z) j.val j.isLt.le (by omega)
  have e : shiftSet i j X = insert i (X.erase j) := ite_eq_left ⟨jx,ix⟩
  refine ⟨shiftSet i j X,e.symm ▸ hs X hx i j ij jx ix,sum_shiftSet_lt ij jx ix,?_⟩
  intro t ht
  rw [e,prefix_move ij jx ix]
  split
  · next h =>
      have := slack t h.1 h.2
      omega
  · exact fit t ht

theorem conflict (hs : Shifted F) (h : EMC.NoThree F) (hx : X ∈ F) (hy : Y ∈ F) (hz : Z ∈ F) :
    ∃ t < n, t+1 < «prefix» X t + «prefix» Y t + «prefix» Z t := by
  by_contra! fit
  suffices ∀ X Y Z, X ∈ F → Y ∈ F → Z ∈ F → Fits X Y Z → False from this X Y Z hx hy hz fit
  intro A B C ha hb hc fits
  induction hw : cost A + cost B + cost C using Nat.strong_induction_on generalizing A B C with
  | _ w ih =>
    subst hw
    by_cases d : Disjoint A B
    · by_cases e : Disjoint A C
      · by_cases f : Disjoint B C
        · exact h ⟨A,ha,B,hb,C,hc,d,e,f⟩
        · have rot : Fits B C A := fun t ht => by have := fits t ht; omega
          obtain ⟨D,hd,lt,r⟩ := improve hs hb f rot
          exact ih (cost D + cost C + cost A) (by omega) D C A hd hc ha r rfl
      · have rot : Fits A C B := fun t ht => by have := fits t ht; omega
        obtain ⟨D,hd,lt,r⟩ := improve hs ha e rot
        exact ih (cost D + cost C + cost B) (by omega) D C B hd hc hb r rfl
    · obtain ⟨D,hd,lt,r⟩ := improve hs ha d fits
      exact ih (cost D + cost B + cost C) (by omega) D B C hd hb hc r rfl

end FK.Finite
