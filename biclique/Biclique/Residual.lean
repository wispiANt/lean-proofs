module
public import Biclique.Half
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {r s n d D : ℕ} {X Y : Family B}

theorem growth (h : Side X Y r s n d) (hd : 0 < d) (hn : 1000*d ≤ n)
    (W : Finset B) (hw : W.card ≤ s) :
    1000*r*(s-W.card) ≤ (live X W).card := by
  have g := h.residual W
  have eq := congrArg (fun t => n*r*t) (Nat.sub_add_cancel hw)
  have j := Nat.mul_le_mul_right (r*(s-W.card)) hn
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith

theorem live_disjoint (X : Family B) (W : Finset B) : Disjoint (live X W) W := by
  rw [disjoint_left]
  intro i hi
  obtain ⟨x,_,dx,ix⟩ := (mem_filter.mp hi).2
  exact disjoint_left.mp dx ix

/-- H is heavy, E inactive, F completely touched. The permutation
alternative is needed only for words avoiding H or H minus one board. -/
theorem left_cases (h : Side X Y r s n d) (hd : 0 < d) (hn : 1000*d ≤ n)
    (sp : Half X D) (dr : D ≤ r)
    (H E F : Finset B)
    (avoid : ∀ W : Finset B, W ⊆ H → (H \ W).card ≤ 1 → Disjoint (H \ W) F →
      ∀ x, X x → Disjoint x W → (x ∩ E).card ≤ D/2) :
    let u := ((E ∪ H)ᶜ).card
    (Y H ∧ H ⊆ F) ∨ s < H.card ∨
      (H.card < s ∧ 500*r*(s-H.card) ≤ u) ∨ (H.card = s ∧ r ≤ 2*u) := by
  let U := (E ∪ H)ᶜ
  have bound (W : Finset B) (sub : W ⊆ H) (one : (H \ W).card ≤ 1)
      (sep : Disjoint (H \ W) F) (le : W.card ≤ s) :
      500*r*(s-W.card) ≤ U.card + (H \ W).card := by
    have g := growth h hd hn W le
    have f := sp W E (avoid W sub one sep)
    have inc : live X W \ E ⊆ U ∪ (H \ W) := by
      intro v hv
      obtain ⟨l,e⟩ := mem_sdiff.mp hv
      by_cases m : v ∈ H
      · exact mem_union_right _ (mem_sdiff.mpr ⟨m,disjoint_left.mp (live_disjoint X W) l⟩)
      exact mem_union_left _ (mem_compl.mpr (by simp [e,m]))
    have b := (card_le_card inc).trans (card_union_le _ _)
    have a := card_sdiff_add_card_inter (live X W) E
    linarith
  dsimp only
  rcases lt_trichotomy H.card s with lt|eq|gt
  · right; right; left
    exact ⟨lt,by simpa [U] using bound H (Subset.refl _) (by simp) (by simp) lt.le⟩
  · by_cases hit : Hits X H
    · by_cases sub : H ⊆ F
      · exact .inl ⟨h.minimum H hit eq.le,sub⟩
      obtain ⟨v,hv,vf⟩ := not_subset.mp sub
      have diff : H \ H.erase v = {v} := by ext; simp; grind
      have g := bound (H.erase v) (erase_subset _ _) (by simp [diff]) (by simp [diff,vf])
        ((card_le_card (erase_subset _ _)).trans eq.le)
      have pos : 0 < s := eq ▸ card_pos.mpr ⟨v,hv⟩
      rw [card_erase_of_mem hv,eq,show s-(s-1)=1 by omega,mul_one,diff,card_singleton] at g
      exact .inr (.inr (.inr ⟨eq,by unfold U at g; omega⟩))
    unfold Hits at hit
    push Not at hit
    obtain ⟨x,hx,dx⟩ := hit
    have f := avoid H (Subset.refl _) (by simp) (by simp) x hx (disjoint_left.mpr dx)
    have inc : x \ E ⊆ U := by
      intro v hv
      obtain ⟨m,e⟩ := mem_sdiff.mp hv
      exact mem_compl.mpr (by simp [e,dx v m])
    have b := card_le_card inc
    have a := card_sdiff_add_card_inter x E
    rw [h.size x hx] at a
    exact .inr (.inr (.inr ⟨eq,by unfold U at b; omega⟩))
  exact .inr (.inl gt)

theorem right_gain (h : Side Y X s r n d) (hd : 0 < d) (hn : 1000*d ≤ n)
    (H V T : Finset B) (a : ℕ) (hv : V.card ≤ a) (hh : H.card ≤ 3*s)
    (hall : ∀ y, Y y → Disjoint y V → y ⊆ T ∪ H)
    (lt : a < r) : 900*s*(r-a) ≤ T.card := by
  have g := growth h hd hn V (by omega)
  have sub : live Y V ⊆ T ∪ H := by
    intro v hv
    obtain ⟨y,hy,dy,vy⟩ := (mem_filter.mp hv).2
    exact hall y hy dy vy
  have b := (card_le_card sub).trans (card_union_le _ _)
  have e := Nat.mul_le_mul_left s (show 1 ≤ r-a by omega)
  have m := Nat.mul_le_mul_left s (Nat.sub_le_sub_left hv r)
  linarith

theorem right_tight (h : Loom X Y r s n d) (hd : 0 < d) (hn : 1000*d ≤ n)
    (hs : 1 ≤ s) (H V : Finset B) (F : Prop)
    (hv : V.card ≤ r) (hh : H.card = s)
    (lift : V.card = r → (∀ y, Y y → Disjoint y V → y = H) → Hits Y V)
    (hall : ∀ y, Y y → Disjoint y V → y ⊆ H)
    (drop : V.card = r → ¬ F → ∃ v ∈ V, ∀ y, Y y → Disjoint y (V.erase v) →
      y ⊆ insert v H) : X V ∧ F := by
  have ve : V.card = r := by
    by_contra ne
    have b := right_gain h.right hd hn H V ∅ V.card le_rfl (by omega)
      (by simpa using hall) (by omega)
    rw [card_empty] at b
    have e := Nat.mul_le_mul_left s (show 1 ≤ r-V.card by omega)
    linarith
  have hit := lift ve (by
    intro y yY dy
    exact eq_of_subset_of_card_le (hall y yY dy) (by rw [hh,h.right.size y yY]))
  refine ⟨h.right.minimum V hit hv,?_⟩
  by_contra bad
  obtain ⟨v,vV,test⟩ := drop ve bad
  have b := card_pos.mpr ⟨v,vV⟩
  have g := growth h.right hd hn (V.erase v) (by rw [card_erase_of_mem vV]; omega)
  rw [card_erase_of_mem vV,show r-(V.card-1)=1 by omega,mul_one] at g
  have sub : live Y (V.erase v) ⊆ insert v H := by
    intro i hi
    obtain ⟨y,hy,dy,iy⟩ := (mem_filter.mp hi).2
    exact test y hy dy iy
  have c := (card_le_card sub).trans (card_insert_le _ _)
  omega
end Biclique
