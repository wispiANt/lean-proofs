module
public import HY.Accounts

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical

variable {α : Type*} [DecidableEq α] {V T e : Finset α} {E : Finset (Finset α)} {x : α}

theorem owned_iff (S : State V E T) (he : e ∈ E) :
    owner (mult T e) (red E T e) = 1 ↔ ∃ y, Light E T y e := by
  rw [owner_eq S.opt he]
  simp [lightBit]

theorem incoming_count (S : State V E T) (_xt : x ∉ T) :
    (incoming E T x).card =
    ((star E x).filter (fun f => owner (mult T f) (red E T f) = 1)).card := by
  have through : ∀ y ∈ incoming E T x, ∃ A, Light E T y A ∧ x ∈ A :=
    fun _ hy => mem_incoming.mp hy
  choose g hg m using through
  refine card_bij g (fun y hy => ?_) (fun y hy z hz eq => ?_) ?_
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hg y hy).2.1,m y hy⟩,
      (owned_iff S (hg y hy).2.1).mpr ⟨y,hg y hy⟩⟩
  · exact (hg z hz).2.2.2.1 y (hg y hy).1 (eq ▸ (hg y hy).2.2.1)
  · intro f hf
    obtain ⟨mem,p⟩ := mem_filter.mp hf
    obtain ⟨fe,xf⟩ := mem_filter.mp mem
    obtain ⟨y,a⟩ := (owned_iff S fe).mp p
    have yi := mem_incoming.mpr ⟨f,a,xf⟩
    exact ⟨y,yi,(hg y yi).unique a⟩

theorem owners_sub :
    ((star E x).filter fun f => owner (mult T f) (red E T f) = 1) ⊆ priv E T x := by
  intro f hf
  obtain ⟨mem,p⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨mem,?_⟩
  unfold owner at p
  split at p
  · exact (by assumption : mult T f = 1 ∧ red E T f = 1).1
  · contradiction

theorem incoming_le (S : State V E T) (hx : x ∈ V) (xt : x ∉ T) :
    (incoming E T x).card ≤ freq (profile E T x) 1 := by
  rw [incoming_count S xt,(S.spec hx).2.2 1 (by decide)]
  exact card_le_card owners_sub

theorem incoming_lt (S : State V E T) (he : e ∈ E) (xe : x ∈ e) (xt : x ∉ T)
    (j : mult T e = 1) (r : red E T e = 0) :
    (incoming E T x).card < freq (profile E T x) 1 := by
  rw [incoming_count S xt,(S.spec ((S.five e he).1 xe)).2.2 1 (by decide)]
  refine card_lt_card ⟨owners_sub,fun rev => ?_⟩
  have no := (mem_filter.mp (rev (show e ∈ priv E T x from
    mem_filter.mpr ⟨mem_filter.mpr ⟨he,xe⟩,j⟩))).2
  simp [owner,j,r] at no

theorem owner_le_incoming (S : State V E T) (he : e ∈ E) (xe : x ∈ e) (xt : x ∉ T) :
    owner (mult T e) (red E T e) ≤ (incoming E T x).card := by
  rw [owner_eq S.opt he, ←incoming_inter S.lin he xe xt]
  exact card_le_card inter_subset_left

theorem incoming_bd (S : State V E T) (hx : x ∈ V) (xt : x ∉ T) :
    (incoming E T x).card ≤ 3 := by
  rw [incoming_count S xt]
  exact (card_le_card (filter_subset _ _)).trans (S.bd x hx)

theorem active_at (S : State V E T) (he : e ∈ E) (xe : x ∈ e) :
    mult T e ∈ active (profile E T x) := by
  have m := mult_label S.five S.opt he
  refine active_iff.mpr ⟨m,?_⟩
  rw [(S.spec ((S.five e he).1 xe)).2.2 _ m]
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,xe⟩,rfl⟩⟩

theorem outside_card (S : State V E T) (he : e ∈ E) :
    (e \ T).card = 5 - mult T e := by
  have := card_inter_add_card_sdiff e T
  have := (S.five e he).2
  unfold mult
  omega

theorem feeders_cap (S : State V E T) (he : e ∈ E) {U} (sub : U ⊆ e \ T) :
    (∑ y ∈ U, ((incoming E T y).card - lightBit E T e)) ≤
      U.card * (3 - lightBit E T e) := by
  have bound : (∑ y ∈ U, ((incoming E T y).card - lightBit E T e)) ≤
      ∑ _y ∈ U, (3 - lightBit E T e) := by
    refine sum_le_sum fun y hy => Nat.sub_le_sub_right ?_ _
    obtain ⟨ye,yt⟩ := mem_sdiff.mp (sub hy)
    exact incoming_bd S ((S.five e he).1 ye) yt
  simpa using bound

theorem feeders_range (S : State V E T) (he : e ∈ E) :
    (feeders E T e).card ∈
      List.range ((5-mult T e)*(3-owner (mult T e) (red E T e))+1) := by
  rw [List.mem_range, Nat.lt_succ_iff, owner_eq S.opt he, ←outside_card S he,
    feeders_card S.lin he]
  exact feeders_cap S he (Subset.refl _)

theorem feeders_at (S : State V E T) (he : e ∈ E) (xe : x ∈ e) (xt : x ∉ T) :
    (incoming E T x).card - owner (mult T e) (red E T e) ≤ (feeders E T e).card ∧
    (feeders E T e).card ≤ (incoming E T x).card - owner (mult T e) (red E T e) +
      (4 - mult T e) * (3 - owner (mult T e) (red E T e)) := by
  have mem : x ∈ e \ T := mem_sdiff.mpr ⟨xe,xt⟩
  have bound := feeders_cap S he (erase_subset x (e \ T))
  rw [card_erase_of_mem mem,outside_card S he,
    show 5 - mult T e - 1 = 4 - mult T e by omega] at bound
  rw [owner_eq S.opt he,feeders_card S.lin he,← add_sum_erase _ _ mem]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left bound _⟩

end HenningYeo.Prices
