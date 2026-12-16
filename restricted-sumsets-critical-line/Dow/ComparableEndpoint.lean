module

public import Dow.BoundarySmall

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! The comparable-size endpoint. We only need a gap as long as the first
span, so we can take a central subarc of that length in the sum. -/

open Finset
open scoped Pointwise
namespace Dow
variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)}
  {x y t : ZMod p} {l m k r : ℕ}

private lemma arc_reps (ht : t ≠ 0) (hl : l ≤ p)
    {q j : ℕ} (hq : q ≤ l) (hm : 2*q ≤ m) (hj : j < l)
    {z : ZMod p} (hz : x + y + (q : ZMod p)*t + (j : ZMod p)*t = z) :
    ∃ S ⊆ arc x t l, #S = q ∧ ∀ a ∈ S, z-a ∈ arc y t m := by
  let u := min j (l-q)
  refine ⟨arc (x + (u : ZMod p)*t) t q, ?_, card_arc ht (hq.trans hl), ?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp ha
    exact mem_arc.mpr ⟨u+i, by omega, by push_cast; ring⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp ha
    refine mem_arc.mpr ⟨q+j-(u+i), by omega, ?_⟩
    rw [Nat.cast_sub (by omega : u+i ≤ q+j), ← hz]
    push_cast
    ring

private lemma charge_reps (hd : Degree X Y D r) {z : ZMod p} (hz : z ∈ Y)
    {S A B : Finset (ZMod p)} (hs : S ⊆ A) (hb : ∀ a ∈ S, z-a ∈ B) :
    #S ≤ #(A \ X) + #(B \ (-D)) + r := by
  let f := fun a => z-a
  let g := fun a => a-z
  have hf : Function.Injective f := fun _ _ he => sub_right_inj.mp he
  have hg : Function.Injective g := fun _ _ he => sub_left_inj.mp he
  let U := S.filter fun a => a ∈ X
  let V := U.filter fun a => z-a ∈ -D
  have h1 : #(S.filter fun a => a ∉ X) ≤ #(A \ X) := by
    apply card_le_card
    intro a ha
    exact mem_sdiff.mpr ⟨hs (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have h2 : #(U.filter fun a => z-a ∉ -D) ≤ #(B \ (-D)) := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro a ha
    exact mem_sdiff.mpr ⟨hb a (mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have h3 : #V ≤ r := by
    apply le_trans _ (hd.col z hz)
    apply card_le_card_of_injOn g _ hg.injOn
    intro a ha
    obtain ⟨hu,hd'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨by simpa [g] using hd', by simpa [g] using (mem_filter.mp hu).2⟩
  have h4 := S.card_filter_add_card_filter_not (fun a => a ∈ X)
  have h5 := U.card_filter_add_card_filter_not (fun a => z-a ∈ -D)
  unfold V U at *
  omega

theorem comparable_labels_upper (hx : X.Nonempty) (hy : Y.Nonempty)
    (hd : Degree X Y D r) (ht : t ≠ 0) (hl : 1000*l ≤ 1000*#X+k)
    (hm : 1000*m ≤ 1000*#(-D)+k) (ha : X ⊆ arc x t l)
    (hb : 10000 * #((-D) \ arc y t m) ≤ k)
    (hk : 100*(r+1) ≤ k) (hkx : k ≤ #X) (hkd : k ≤ #(-D)) (hlp : l ≤ p) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  have hxl := (card_le_card ha).trans (card_arc_le ..)
  have hby := card_arc_le y t m
  have hd' := le_card_sdiff (arc y t m) (-D)
  have h1 := card_sdiff_add_card (arc y t m) (-D)
  have h2 := card_sdiff_add_card (-D) (arc y t m)
  rw [union_comm] at h2
  have h3 := card_sdiff_add_card_eq_card ha
  have h4 := card_arc_le x t l
  let q := k/4
  apply arc_gap_upper hx hy hd (y := x+y+(q : ZMod p)*t) ht (l := l-1) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)])
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨j,hj,he⟩ := mem_arc.mp hz'
  obtain ⟨S,hS,hq,hB⟩ := arc_reps ht hlp (q := q) (m := m) (j := j) (by omega) (by omega) (by omega) he
  have := charge_reps hd hz hS hB
  omega

theorem comparable_summands_upper (hx : X.Nonempty) (hy : Y.Nonempty)
    (hd : Degree X Y D r) (ht : t ≠ 0) (ha : X ⊆ arc x t l)
    (hb : -Y ⊆ arc y t m) (hp : l+m ≤ p) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  have hxl := (card_le_card ha).trans (card_arc_le ..)
  have hx' := card_pos.mpr hx
  apply arc_gap_upper hx hy hd (y := -y+t) ht (l := l-1) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)])
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,hi,he⟩ := mem_arc.mp hz'
  obtain ⟨j,hj,hj'⟩ := mem_arc.mp (hb (show -z ∈ -Y by simpa))
  have heq : ((i+j+1 : ℕ) : ZMod p)*t = 0 := by
    push_cast
    linear_combination he + hj'
  have hv := congrArg ZMod.val ((mul_eq_zero.mp heq).resolve_right ht)
  rw [ZMod.val_natCast_of_lt (by omega : i+j+1 < p), ZMod.val_zero] at hv
  omega

end Dow
