module

public import GeneralPosition.Receiver

@[expose] public section

open Finset Classical
namespace Cascade
noncomputable section

theorem excess_gain {α β : Type} [DecidableEq α] [DecidableEq β] (p : α → β)
    {T D : Finset α} {c i : ℕ} (hh : ∀ x ∈ D, ∀ y ∈ D, p x = p y)
    (hc : c+1 ≤ D.card) (hi : 2 ≤ i) (h : (D ∩ T).card < i) :
    excess p T + (c+2-i) ≤ excess p (T ∪ D) := by
  have he := card_union_add_card_inter T D
  rw [inter_comm] at he
  have ht := card_image_le (s := T) (f := p)
  unfold excess
  rw [image_union]
  by_cases hn : (D ∩ T).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hd,ht'⟩ := mem_inter.mp hx
    have hs : D.image p ⊆ T.image p :=
      image_subset_iff.mpr fun y hy => mem_image.mpr ⟨x,ht',hh x hd y hy⟩
    rw [union_eq_left.mpr hs]
    have := card_le_card (inter_subset_left (s₁ := D) (s₂ := T))
    omega
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at he
  have hl : (D.image p).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact hh z hz w hw
  have := card_union_le (T.image p) (D.image p)
  omega

namespace Failure.Receiver
variable {d r k : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
  {Y S P B : Finset (Point d)} {i : Fin r} {c : ℕ}
  {W : f.Receiver J Y S i c} {p q : Point d → ℝ} {y : Point d}

theorem State.gain (_h : W.State P p) (hq : W.State (insert y P) q)
    (he : ∀ z ∈ P, q z = p z) (hb : B ⊆ insert y P)
    {F : W.row.Change B} (hf : F.Tight q)
    {j : ℕ} (hj : 2 ≤ j) (hn : (F.drop ∩ W.pins P p).card < j) :
    W.values P p + (c+2-j) ≤ W.values (insert y P) q := by
  have hs : W.pins P p ∪ F.drop ⊆ W.pins (insert y P) q := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨hz,A,ha,E,ht,hh⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hz,A,ha.trans (subset_insert _ _),E,
        ht.extend (fun u hu => he u (ha hu)),hh⟩
    exact mem_filter.mpr ⟨F.inside h,B,hb,F,hf,h⟩
  exact (excess_gain (W.row.profile f.X) (fun _ h _ h' => F.tied h h')
    (ready_change (W := W) hq.1 hb F) hj hn).trans (excess_mono _ hs)

theorem State.step (h : W.State P p) (j : ℕ) (hj : 2 ≤ j) :
    let L := candidates f J Y S i P
    let t := (S ∩ f.strict J Y).card
    let v := W.values P p
    (∃ y ∈ L, ∃ q, W.State (insert y P) q ∧ v + (c+2-j) ≤ W.values (insert y P) q) ∨
      j*(j-1)*L.card ≤ min (t*(t-1)) (v*(v+1)) := by
  classical
  let L := candidates f J Y S i P
  let T := W.pins P p ∩ f.strict J Y
  have hd : Disjoint L P := by
    apply disjoint_left.mpr
    intro y hy hp
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_union_right _ hp)
  dsimp only
  by_cases hstep : ∃ y ∈ L, ∃ q, W.State (insert y P) q ∧
      W.values P p + (c+2-j) ≤ W.values (insert y P) q
  · exact Or.inl hstep
  right
  have hex (y) (hy : y ∈ L) :
      ∃ D : Finset (Point d), D ⊆ T ∧ j ≤ D.card ∧
      ∃ q, W.row.Prices (insert y P) q ∧ (∀ z ∈ P, q z = p z) ∧
      ∃ B ⊆ insert y P, y ∈ B ∧ ∃ F : W.row.Change B, F.Tight q ∧ D ⊆ F.drop := by
    obtain ⟨q,hq,he,B,hb,hyb,F,hf⟩ := h.test hy
    refine ⟨F.drop ∩ W.pins P p,subset_inter inter_subset_right
      (h.old_release (disjoint_left.mp hd hy) hq hb hyb F),?_,q,hq.2.1,he,B,hb,hyb,F,hf,
      inter_subset_left⟩
    exact le_of_not_gt fun hn => hstep ⟨y,hy,q,hq,h.gain hq he hb hf hj hn⟩
  choose! D hD using hex
  have hb := h.2.1.old_pins (T := T) (fun _ hi => (mem_filter.mp (mem_inter.mp hi).1).2)
    L hd j D hD
  have ht : T.card ≤ (S ∩ f.strict J Y).card :=
    card_le_card (inter_subset_inter_right (filter_subset _ _))
  have hv : Cascade.excess (W.row.profile f.X) T ≤ W.values P p :=
    excess_mono _ inter_subset_left
  exact hb.trans (min_le_min (Nat.mul_le_mul ht (Nat.sub_le_sub_right ht _))
    (Nat.mul_le_mul hv (Nat.add_le_add_right hv _)))

end Failure.Receiver
end
end Cascade
