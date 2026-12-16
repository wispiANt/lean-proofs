module

public import Dow.Arc
public import Dow.Boundary

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow

variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {r : ℕ}

/-- One empty arc in Y suffices to cut the two summands. -/
theorem arc_gap_upper (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    {x y t : ZMod p} {l : ℕ} (ht : t ≠ 0) (hl : l < p)
    (hs : X ⊆ arc x t (l+1)) (hg : Disjoint Y (arc y t l)) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  let f : ZMod p →+ ZMod p := ⟨⟨fun a => a/t, zero_div _⟩, fun a b => add_div a b t⟩
  have hf : Function.Injective f := by
    intro a b he
    change a/t = b/t at he
    rw [div_left_inj' ht] at he
    exact he
  apply two_span_upper hx hy hd f hf (-(x/t)) (-(y/t) - (l : ZMod p))
    (m := l) (n := p-1-l) (by omega)
  · intro a ha
    change (a/t + -(x/t)).val ≤ l
    rw [← sub_eq_add_neg, ← sub_div]
    exact Nat.le_of_lt_succ ((mem_arc_iff_val ht hl).mp (hs ha))
  · intro b hb
    have h := mt (mem_arc_iff_val (x := y) (a := b) ht hl.le).mpr
      (disjoint_left.mp hg hb)
    change (b/t + (-(y/t) - (l : ZMod p))).val ≤ p-1-l
    rw [← add_sub_assoc, ← sub_eq_add_neg, ← sub_div,
        ZMod.val_sub (by rw [ZMod.val_natCast_of_lt hl]; omega), ZMod.val_natCast_of_lt hl]
    have := ZMod.val_lt ((b-y)/t)
    omega

/-- Overlap of two dense arcs gives every short difference. -/
theorem half_diff {x t : ZMod p} {l s : ℕ} (hs : X ⊆ arc x t (l+1))
    (hc : l+1+s < 2 * #X) :
    ∃ a ∈ X, ∃ b ∈ X, a-b = (s : ZMod p)*t := by
  let B := X.image (fun b => b + (s : ZMod p)*t)
  have hsub : X ∪ B ⊆ arc x t (l+1+s) := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨i,hi,he⟩ := mem_arc.mp (hs h)
      exact mem_arc.mpr ⟨i, by omega, he⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := mem_arc.mp (hs hb)
      exact mem_arc.mpr ⟨i+s, by omega, by push_cast; ring⟩
  have h := (card_le_card hsub).trans (card_arc_le _ _ _)
  have hdis : ¬ Disjoint X B := by
    intro hd
    rw [card_union_of_disjoint hd] at h
    have hb : #B = #X := card_image_of_injective _ (add_left_injective _)
    omega
  obtain ⟨a, ha, hb⟩ := not_disjoint_iff.mp hdis
  obtain ⟨b, hbb, rfl⟩ := mem_image.mp hb
  exact ⟨_, ha, b, hbb, add_sub_cancel_left _ _⟩

/-- A violating family makes every row difference a near-period of D. -/
theorem row_loss (hd : Degree X Y D r) (hbad : p+1+2*r < #D+#X+#Y)
    {a b : ZMod p} (ha : a ∈ X) (hb : b ∈ X) : loss D (a-b) + 2 ≤ #X := by
  let U := D.filter fun i => a-i ∉ Y
  let V := (D.filter fun i => i+(a-b) ∉ D).filter fun i => b-i ∉ Y
  have hu := card_filter_add_card_filter_not (s := D) (fun i => a-i ∈ Y)
  have hv := card_filter_add_card_filter_not (s := D.filter fun i => i+(a-b) ∉ D)
    (fun i => b-i ∈ Y)
  have hb' := (card_le_card (filter_subset_filter (fun i => b-i ∈ Y)
    (filter_subset (fun i => i+(a-b) ∉ D) D))).trans (hd.row b hb)
  have ha' := hd.row a ha
  let W := V.image fun i => i+(a-b)
  have hw : #W = #V := card_image_of_injective _ (add_left_injective _)
  have hdis : Disjoint U W := by
    apply disjoint_left.mpr
    intro i hi hw'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw'
    exact (mem_filter.mp (mem_filter.mp hj).1).2 (mem_filter.mp hi).1
  have hsub : (U ∪ W).image (fun i => a-i) ⊆ Yᶜ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply mem_compl.mpr
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp h).2
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      rw [show a-(j+(a-b)) = b-j by ring]
      exact (mem_filter.mp hj).2
  have h := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ he => sub_right_inj.mp he),
      card_union_of_disjoint hdis, hw, card_compl, ZMod.card] at h
  have hy := card_le_univ Y
  rw [ZMod.card] at hy
  unfold U V at h
  unfold loss
  omega

theorem good_window {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A S : Finset G} {k q : ℕ}
    (h : ∀ s ∈ S, loss A s ≤ k) (hc : #S * k < #A * q) :
    ∃ b ∈ A, #(S.filter fun s => b+s ∉ A) < q := by
  by_contra! hn
  have hh : #A*q ≤ #S*k := calc
    _ = ∑ _b ∈ A, q := by simp
    _ ≤ ∑ b ∈ A, #(S.filter fun s => b+s ∉ A) := sum_le_sum hn
    _ = ∑ s ∈ S, loss A s := by
      simp only [loss, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _s ∈ S, k := sum_le_sum h
    _ = _ := by simp
  omega

/-- The unbalanced case after localization of the shorter summand.
The last size condition handles the two alternatives in the window estimate. -/
theorem narrow_upper (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    {x t : ZMod p} {l : ℕ} (ht : t ≠ 0) (hl : l < p)
    (hs : X ⊆ arc x t (l+1))
    (hc : l+1+(l+1)/2 < 2 * #X)
    (hsize : (l+1+(l+1)) * (2 * #X) < #D * (#X-r)) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  by_contra! hbad
  have hshort (s : ℕ) (h : s ≤ (l+1)/2) : loss D ((s : ZMod p)*t) ≤ #X := by
    obtain ⟨a,ha,b,hb,he⟩ := half_diff (s := s) hs (by omega)
    rw [← he]
    have := row_loss hd hbad ha hb
    omega
  have hfull (s : ℕ) (h : s ≤ l) : loss D ((s : ZMod p)*t) ≤ 2*#X := by
    have he : (s : ZMod p)*t = (↑(s/2 : ℕ) : ZMod p)*t + (↑(s-s/2 : ℕ) : ZMod p)*t := by
      rw [← add_mul, ← Nat.cast_add, show s/2+(s-s/2) = s by omega]
    rw [he, two_mul]
    exact (loss_add _ _ _).trans (Nat.add_le_add (hshort _ (by omega)) (hshort _ (by omega)))
  let S := arc 0 t (l+1) ∪ arc 0 (-t) (l+1)
  have hS : #S ≤ l+1+(l+1) :=
    (card_union_le _ _).trans (Nat.add_le_add (card_arc_le _ _ _) (card_arc_le _ _ _))
  have hwin : ∀ s ∈ S, loss D s ≤ 2*#X := by
    intro s h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_arc.mp h
      rw [zero_add]
      exact hfull j (by omega)
    · obtain ⟨j,hj,rfl⟩ := mem_arc.mp h
      rw [zero_add, mul_neg, loss_neg]
      exact hfull j (by omega)
  obtain ⟨b,hb,hgood⟩ := good_window hwin ((Nat.mul_le_mul_right _ hS).trans_lt hsize)
  apply hbad.not_ge
  apply arc_gap_upper hx hy hd (y := x-b) ht hl hs
  apply disjoint_left.mpr
  intro y hy' hya
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hya
  let z := x-b+(j : ZMod p)*t
  have hshift (a : ZMod p) (ha : a ∈ X) : a-z-b ∈ S := by
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp (hs ha)
    by_cases h : j ≤ i
    · apply mem_union_left
      exact mem_arc.mpr ⟨i-j, by omega, by unfold z; rw [Nat.cast_sub h]; ring⟩
    · apply mem_union_right
      exact mem_arc.mpr ⟨j-i, by omega, by unfold z; rw [Nat.cast_sub (by omega : i ≤ j)]; ring⟩
  have h1 : #(X.filter fun a => a-z ∉ D) ≤ #(S.filter fun s => b+s ∉ D) := by
    apply card_le_card_of_injOn (fun a => a-z-b)
    · intro a ha
      obtain ⟨ha,hna⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hshift a ha, by rw [add_sub_cancel]; exact hna⟩
    · intro a _ c _ he
      exact sub_left_inj.mp (sub_left_inj.mp he)
  have h2 : #(X.filter fun a => a-z ∈ D) ≤ r := by
    apply le_trans _ (hd.col z hy')
    apply card_le_card_of_injOn (fun a => a-z)
    · intro a ha
      obtain ⟨ha,hda⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hda, by rw [add_sub_cancel]; exact ha⟩
    · intro a _ c _ he
      exact sub_left_inj.mp he
  have := card_filter_add_card_filter_not (s := X) (fun a => a-z ∈ D)
  omega


theorem narrow_upper_of_span (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    {x t : ZMod p} {l : ℕ} (ht : t ≠ 0) (hl : l < p)
    (hs : X ⊆ arc x t (l+1))
    (hc : 1000*l ≤ 1003*(#X-1)) (hm : r < #X)
    (hsize : (2*r ≤ #X ∧ 16 * #X ≤ #D) ∨ 6*#X*#X < #D) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  apply narrow_upper hx hy hd ht hl hs (by omega)
  have h1 := Nat.mul_le_mul_right (2*#X) (show l+1+(l+1) ≤ 3*#X by omega)
  have h2 : 0 < #X * #X := Nat.mul_pos (by omega) (by omega)
  apply h1.trans_lt
  rcases hsize with ⟨ha,hb⟩|h
  · have h3 := Nat.mul_le_mul_right (#X-r) hb
    have h4 := Nat.mul_le_mul_left (8*#X) (show #X ≤ 2*(#X-r) by omega)
    nlinarith only [h2,h3,h4]
  · have h3 := Nat.mul_le_mul_left (#D) (show 1 ≤ #X-r by omega)
    nlinarith only [h,h3]

private def fifth (a : ZMod p) : Fin 5 :=
  ⟨5*a.val / p, (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
    (by have := ZMod.val_lt a; omega)⟩

private lemma fifth_close {a b : ZMod p} (h : fifth a = fifth b) :
    (a-b+(↑(p/5 : ℕ) : ZMod p)).val ≤ 2*(p/5) := by
  have hp := (Fact.out : p.Prime).pos
  have he : 5*a.val / p = 5*b.val / p := congrArg Fin.val h
  have ha := Nat.div_mul_le_self (5*a.val) p
  have hb := Nat.div_mul_le_self (5*b.val) p
  have ha' : 5*a.val < 5*a.val / p * p + p := Nat.lt_div_mul_add hp
  have hb' : 5*b.val < 5*b.val / p * p + p := Nat.lt_div_mul_add hp
  rw [he] at ha ha'
  have hh : (↑(a.val + p/5 - b.val : ℕ) : ZMod p) = a-b+(↑(p/5 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : b.val ≤ a.val + p/5), Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [← hh, ZMod.val_natCast_of_lt (by omega : a.val + p/5 - b.val < p)]
  omega

/-- For tiny total size, choose a common dilation by pigeonholing into fifths. -/
theorem fifths_upper (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (hp : 5^(#X+#Y) < p) : #D + #X + #Y ≤ p + 1 + 2*r := by
  let F : ZMod p → (↥X → Fin 5) × (↥Y → Fin 5) :=
    fun z => (fun x => fifth (z*x.val), fun y => fifth (z*y.val))
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, ZMod.card, pow_add] using hp)
  let f : ZMod p →+ ZMod p :=
    ⟨⟨fun z => (a-b)*z, mul_zero _⟩, fun x y => mul_add _ x y⟩
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ (sub_ne_zero.mpr hab) h
  have hpos := (Fact.out : p.Prime).pos
  apply two_span_upper hx hy hd f hf (↑(p/5 : ℕ)) (↑(p/5 : ℕ))
    (m := 2*(p/5)) (n := 2*(p/5)) (by omega)
  · intro x h
    change ((a-b)*x+_).val ≤ _
    rw [sub_mul]
    exact fifth_close (congrFun (congrArg Prod.fst he) ⟨x,h⟩)
  · intro y h
    change ((a-b)*y+_).val ≤ _
    rw [sub_mul]
    exact fifth_close (congrFun (congrArg Prod.snd he) ⟨y,h⟩)

end Dow
