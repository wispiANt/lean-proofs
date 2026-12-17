module
public import Biclique.Count
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {r s M n d : ℕ} {X Y : Family B}
variable {S : Finset (Cell B r s M)}

theorem progression_growth (h : Side X Y r s n d) (hd : 0 < d) (hn : 10*d ≤ n)
    (W : Finset B) (hw : W.card ≤ s) :
    10*r*(s-W.card) ≤ (live X W).card := by
  have g := h.residual W
  have eq := congrArg (fun t => n*r*t) (Nat.sub_add_cancel hw)
  have j := Nat.mul_le_mul_right (r*(s-W.card)) hn
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith

def LeftOK (X : Family B) (S : Finset (Cell B r s M)) :=
  (heavy S).card = s ∧ Hits X (heavy S) ∧ ∀ v ∈ heavy S, (blocked S v).card = r
def RightOK (S : Finset (Cell B r s M)) :=
  (dense S).card = r ∧ (boards (dense S)).card = r ∧
    ∀ w ∈ dense S, (picked S w).card = s*M

theorem progression_left_cases (h : Side X Y r s n d) (hd : 0 < d) (hn : 10*d ≤ n)
    (sp : Spread X s) (ht : LeftTest X S) (hb : S.card ≤ 2*r*s*M)
    (hs : 1 ≤ s) (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M) :
    let u := ((inactive S ∪ heavy S)ᶜ).card
    let a := (heavy S).card
    LeftOK X S ∨ s+1 ≤ a ∨ (a+1 ≤ s ∧ 9*r*(s-a) ≤ u) ∨ (a = s ∧ r-4*s ≤ u) := by
  let H := heavy S
  let E := inactive S
  let U := (E ∪ H)ᶜ
  have hall (x : Finset B) (hx : X x) (ho : (x ∩ H).card ≤ 1)
      (hi : ∀ v ∈ x ∩ H, (blocked S v).card < r) : (x ∩ E).card ≤ 4*s := by
    have eq : x ∩ E = x.filter fun v => (blocked S v).card = 0 := by
      ext; simp [E,inactive]
    rw [eq]; exact left_hall ht hb hs hr hm hx (h.size x hx) ho hi
  have split (x : Finset B) (dx : Disjoint x H) :
      x.card ≤ (x ∩ E).card + U.card := by
    have sub : x \ E ⊆ U := fun v hv => mem_compl.mpr (fun he =>
      (mem_union.mp he).elim (mem_sdiff.mp hv).2 (disjoint_left.mp dx (mem_sdiff.mp hv).1))
    have := card_le_card sub
    have := card_sdiff_add_card_inter x E
    omega
  have small (x : Finset B) (hx : X x) (dx : Disjoint x H) : (x ∩ E).card ≤ 4*s := by
    apply hall x hx <;> simp [disjoint_iff_inter_eq_empty.mp dx]
  have dl (W : Finset B) : Disjoint (live X W) W := by
    rw [disjoint_left]; intro i hi
    obtain ⟨x,_,dx,ix⟩ := (mem_filter.mp hi).2
    exact disjoint_left.mp dx ix
  dsimp only
  change LeftOK X S ∨ s+1 ≤ H.card ∨ (H.card+1 ≤ s ∧ 9*r*(s-H.card) ≤ U.card) ∨
    (H.card = s ∧ r-4*s ≤ U.card)
  rcases lt_trichotomy H.card s with lt|eq|gt
  · have g := progression_growth h hd hn H lt.le
    have p := sp H E small
    have f := split _ (dl H)
    exact .inr (.inr (.inl ⟨lt,by linarith⟩))
  · by_cases hit : Hits X H
    · by_cases full : ∀ v ∈ H, (blocked S v).card = r
      · exact .inl ⟨eq,hit,full⟩
      push Not at full
      obtain ⟨v,hv,hv'⟩ := full
      have lt : (blocked S v).card < r :=
        lt_of_le_of_ne (by simpa using card_le_univ (blocked S v)) hv'
      -- Use the full residual union after dropping one incomplete board.
      have p := sp (H.erase v) E (by
        intro z hz dz
        have subz : z ∩ H ⊆ {v} := by
          intro i hi
          obtain ⟨iz,ih⟩ := mem_inter.mp hi
          exact mem_singleton.mpr (by by_contra ne; exact disjoint_left.mp dz iz (mem_erase.mpr ⟨ne,ih⟩))
        exact hall z hz (by simpa using card_le_card subz)
          (fun i hi => (mem_singleton.mp (subz hi)).symm ▸ lt))
      let Z := live X (H.erase v)
      have gain := progression_growth h hd hn (H.erase v) (by rw [card_erase_of_mem hv]; omega)
      rw [card_erase_of_mem hv,eq,show s-(s-1)=1 by omega,mul_one] at gain
      have subZ : Z \ E ⊆ insert v U := by
        intro i hi
        obtain ⟨iz,ie⟩ := mem_sdiff.mp hi
        by_cases ne : i = v
        · exact mem_insert.mpr (.inl ne)
        have ih : i ∉ H := fun ih => disjoint_left.mp (dl _) iz (mem_erase.mpr ⟨ne,ih⟩)
        exact mem_insert_of_mem (mem_compl.mpr (by simp [ie,ih]))
      have := (card_le_card subZ).trans (card_insert_le _ _)
      have := card_sdiff_add_card_inter Z E
      exact .inr (.inr (.inr ⟨eq,by unfold Z at *; omega⟩))
    · unfold Hits at hit
      push Not at hit
      obtain ⟨x,hx,dx⟩ := hit
      have := split x (disjoint_left.mpr dx)
      have := small x hx (disjoint_left.mpr dx)
      have := h.size x hx
      exact .inr (.inr (.inr ⟨eq,by omega⟩))
  exact .inr (.inl gt)

theorem right_cases (h : Side Y X s r n d) (hd : 0 < d) (hn : 10*d ≤ n)
    (ht : RightTest Y S) (hb : S.card ≤ 2*r*s*M)
    (hs : 1 ≤ s) (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M)
    (hh : (heavy S).card ≤ 3*s) :
    let v := (many S \ (heavy S ∪ boards (dense S))).card
    let a := (dense S).card
    RightOK S ∨ r+1 ≤ a ∨ (a+1 ≤ r ∧ 7*s*(r-a) ≤ v) ∨ (a = r ∧ 7*s-1 ≤ v) := by
  let D := dense S
  let V := boards D
  let H := heavy S
  let G := many S \ (H ∪ V)
  have cv : V.card ≤ D.card := card_image_le
  have gain (W : Finset B) (hw : W.card ≤ r)
      (ho : ∀ y, Disjoint y W → (D.filter fun w => w.1.1 ∈ y).card ≤ 1)
      (hi : ∀ w ∈ D, board w ∉ W → (picked S w).card < s*M) :
      10*s*(r-W.card) ≤ G.card + 3*s + (V \ W).card := by
    have sub : live Y W ⊆ G ∪ H ∪ (V \ W) := by
      intro v hv
      obtain ⟨y,hy,dy,vy⟩ := (mem_filter.mp hv).2
      have m : v ∈ many S := mem_filter.mpr ⟨mem_univ _,
        right_hall ht hb hs hr hm hy (h.size y hy) (ho y dy)
          (fun w hw wy => hi w hw (disjoint_left.mp dy wy)) v vy⟩
      by_cases vv : v ∈ V
      · exact mem_union_right _ (mem_sdiff.mpr ⟨vv,disjoint_left.mp dy vy⟩)
      by_cases vh : v ∈ H
      · exact mem_union_left _ (mem_union_right _ vh)
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨m,by simp [vh,vv]⟩))
    have := (progression_growth h hd hn W hw).trans (card_le_card sub)
    have := card_union_le (G ∪ H) (V \ W)
    have := card_union_le G H
    change H.card ≤ _ at hh
    omega
  have base (hv : V.card ≤ r) : 10*s*(r-V.card) ≤ G.card + 3*s := by
    have f (w) (hw : w ∈ D) : board w ∈ V := mem_image_of_mem _ hw
    have g := gain V hv (by
      intro y dy
      have emp : (D.filter fun w => w.1.1 ∈ y) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        exact disjoint_left.mp dy (mem_filter.mp hw).2 (f w (mem_filter.mp hw).1)
      simp [emp]) (fun w hw bad => (bad (f w hw)).elim)
    simpa using g
  dsimp only
  change RightOK S ∨ r+1 ≤ D.card ∨ (D.card+1 ≤ r ∧ 7*s*(r-D.card) ≤ G.card) ∨
    (D.card = r ∧ 7*s-1 ≤ G.card)
  rcases lt_trichotomy D.card r with lt|eq|gt
  · have g := base (by omega)
    have f := Nat.mul_le_mul_left (10*s) (show r-D.card ≤ r-V.card by omega)
    have z := Nat.le_mul_of_pos_right s (show 0 < r-D.card by omega)
    exact .inr (.inr (.inl ⟨lt,by linarith⟩))
  · by_cases ev : V.card = r
    · by_cases full : ∀ w ∈ D, (picked S w).card = s*M
      · exact .inl ⟨eq,ev,full⟩
      push Not at full
      obtain ⟨w,hw,bad⟩ := full
      have inj : Set.InjOn (board : Row B r M → B) ↑D := card_image_iff.mp (ev.trans eq.symm)
      have vw : board w ∈ V := mem_image_of_mem _ hw
      have sub : V \ V.erase (board w) ⊆ {board w} := by
        intro i hi; simp at hi; simp; grind
      have le := card_le_card sub
      rw [card_singleton] at le
      have only (z) (hz : z ∈ D) (nz : board z ∉ V.erase (board w)) : z = w :=
        inj hz hw (mem_singleton.mp (sub (mem_sdiff.mpr ⟨mem_image_of_mem _ hz,nz⟩)))
      have g := gain (V.erase (board w)) (by rw [card_erase_of_mem vw]; omega) (by
        intro y dy
        apply card_le_one.mpr
        intro i hi j hj
        have one (z) (hz : z ∈ D.filter fun t => t.1.1 ∈ y) :=
          only z (mem_filter.mp hz).1 (disjoint_left.mp dy (mem_filter.mp hz).2)
        exact (one i hi).trans (one j hj).symm) (by
        intro z hz nz
        rw [only z hz nz]
        exact lt_of_le_of_ne (by simpa using card_le_univ (picked S w)) bad)
      have rp : 0 < r := by nlinarith
      rw [card_erase_of_mem vw,ev,show r-(r-1)=1 by omega,mul_one] at g
      exact .inr (.inr (.inr ⟨eq,by omega⟩))
    have g := base (by omega)
    have := Nat.le_mul_of_pos_right (10*s) (show 0 < r-V.card by omega)
    exact .inr (.inr (.inr ⟨eq,by omega⟩))
  exact .inr (.inl gt)
end Biclique
