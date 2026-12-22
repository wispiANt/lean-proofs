module

public import EH26.Lower85.Logs

/-! One entropy step. If the counts `a` of the children of every parent block c
add up to at most the count `b c`, then the entropy gained by passing from the
parent partition `v` to the child partition `u` is at most the average decrease
of the logarithm of the count. -/

@[expose] public section
namespace Count
open Erdos838.Core EH25.Opt EH25.Opt.Log
open scoped Classical

section
variable {ι β : Type} [DecidableEq β] {is : List ι} {bs : List β} {w : ι → Rat}

theorem total_same (l : List ι) (f g : ι → Rat) (h : ∀ x ∈ l, f x = g x) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [total, total, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem total_nn (l : List ι) (f : ι → Rat) (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ total l f := by
  have := total_le l (fun _ => 0) f h
  rwa [total_const, Rat.mul_zero] at this

theorem labels_total (hu : bs.Nodup) (u : ι → β) (hl : ∀ x ∈ is, u x ∈ bs) (g : β → Rat) :
    total is (fun x => w x * g (u x)) = total bs (fun b => merge is u w b * g b) := by
  rw [← merge_total is bs u _ hu hl]
  apply total_same
  intro b _
  unfold merge
  rw [Rat.mul_comm, ← total_mul]
  apply total_same
  intro x _
  by_cases h : u x = b
  · simp only [h]; exact Rat.mul_comm _ _
  · simp only [if_neg h, Rat.mul_zero]

theorem total_nil (l : List ι) (f : ι → Rat) (h : ∀ x ∈ l, f x = 0) : total l f ≤ 0 := by
  rw [total_same l f (fun _ => 0) h, total_const, Rat.mul_zero]; exact Rat.le_refl

variable (nn : ∀ x ∈ is, 0 ≤ w x)
include nn

theorem merge_nn (u : ι → β) (b : β) : 0 ≤ merge is u w b :=
  total_nn _ _ fun x hx => by
    split
    · exact nn x hx
    · exact Rat.le_refl

omit [DecidableEq β] nn in
theorem total_ge (l : List ι) (f : ι → Rat) (h : ∀ x ∈ l, 0 ≤ f x) {x : ι} (hx : x ∈ l) :
    f x ≤ total l f := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    have a := total_nn l f (fun z hz => h z (by simp [hz]))
    have b := h y (by simp)
    rw [total]
    rcases List.mem_cons.mp hx with rfl | t
    · grind
    · have := ih (fun z hz => h z (by simp [hz])) t; grind

theorem merge_ge (u : ι → β) {x : ι} (hx : x ∈ is) : w x ≤ merge is u w (u x) := by
  have := total_ge is (fun i => if u i = u x then w i else 0)
    (fun i hi => by
      show 0 ≤ if u i = u x then w i else 0
      split
      · exact nn i hi
      · exact Rat.le_refl) hx
  simpa using! this

/-- The Gibbs sum. -/
theorem ratio_sum (hu : bs.Nodup) (u v : ι → β) (lu : ∀ x ∈ is, u x ∈ bs) (lv : ∀ x ∈ is, v x ∈ bs)
    (a b : β → Nat)
    (kids : ∀ c ∈ bs, sm (bs.filter fun d => decide (∃ x ∈ is, 0 < w x ∧ u x = d ∧ v x = c)) a ≤ b c) :
    total is (fun x => w x * ((merge is v w (v x) * ((b (v x) : Nat):Rat)⁻¹) *
      ((merge is u w (u x))⁻¹ * ((a (u x) : Nat):Rat)))) ≤ total is w := by
  rw [← merge_total is bs v _ hu lv, ← merge_total is bs v w hu lv]
  apply total_le
  intro c hc
  let C : Rat := merge is v w c * ((b c : Nat):Rat)⁻¹
  have hC : 0 ≤ C := Rat.mul_nonneg (merge_nn nn v c) (by
    rcases Nat.eq_zero_or_pos (b c) with h | h
    · rw [h]; decide +kernel
    · exact Rat.le_of_lt (inv_range h).1)
  let kid : β → Prop := fun d => ∃ x ∈ is, 0 < w x ∧ u x = d ∧ v x = c
  have zero : ∀ x ∈ is, ¬ 0 < w x → w x = 0 := fun x hx h => by have := nn x hx; grind
  have an : ∀ d, (0:Rat) ≤ (a d : Nat) := fun d => Rat.natCast_nonneg
  have inner : ∀ d ∈ bs, merge is u (fun x => if v x = c then w x * ((merge is v w (v x) *
      ((b (v x) : Nat):Rat)⁻¹) * ((merge is u w (u x))⁻¹ * ((a (u x) : Nat):Rat))) else 0) d ≤
      if kid d then C * (a d : Nat) else 0 := by
    intro d _
    unfold merge
    by_cases k : kid d
    · rw [if_pos k]
      obtain ⟨y, hy, py, ey, _⟩ := k
      have pd : 0 < merge is u w d := by
        have := merge_ge nn u hy; rw [ey] at this; grind
      have e : C * (a d : Nat) = (C * ((merge is u w d)⁻¹ * (a d : Nat))) * merge is u w d := by
        have := Rat.mul_inv_cancel _ (Rat.ne_of_gt pd); grind
      rw [e]
      conv => rhs; unfold merge
      rw [← total_mul]
      apply total_le
      intro x hx
      have q := Rat.mul_nonneg (Rat.mul_nonneg hC (Rat.mul_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr pd)) (an d))) (nn x hx)
      by_cases h : u x = d
      · by_cases h' : v x = c
        · simp only [h, h']
          show w x * (C * ((merge is u w d)⁻¹ * _)) ≤ _
          rw [Rat.mul_comm]; exact Rat.le_refl
        · simp only [if_pos h, if_neg h']; exact q
      · simp only [if_neg h, Rat.mul_zero]; exact Rat.le_refl
    · rw [if_neg k]
      refine total_nil _ _ (fun x hx => ?_)
      by_cases h : u x = d
      · by_cases h' : v x = c
        · have := zero x hx (fun p => k ⟨x, hx, p, h, h'⟩)
          simp only [if_pos h, if_pos h', this, Rat.zero_mul]
        · simp only [if_pos h, if_neg h']
      · simp only [if_neg h]
  have s := total_le bs _ _ inner
  rw [merge_total is bs u _ hu lu] at s
  refine Rat.le_trans s ?_
  have cast : ∀ l : List β, total l (fun d => if kid d then C * (a d : Nat) else 0) =
      C * ((sm (l.filter fun d => decide (kid d)) a : Nat):Rat) := by
    intro l
    induction l with
    | nil => simp [total, sm]
    | cons d l ih =>
      by_cases h : kid d
      · rw [List.filter_cons_of_pos (by simpa using h), total, ih, if_pos h, sm, Rat.natCast_add, Rat.mul_add]
      · rw [List.filter_cons_of_neg (by simpa using h), total, ih, if_neg h, Rat.zero_add]
  rw [cast]
  have k := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (kids c hc)) hC
  refine Rat.le_trans k ?_
  rcases Nat.eq_zero_or_pos (b c) with h | h
  · rw [h]; have := merge_nn nn v c; simp; exact this
  · have e := Rat.inv_mul_cancel _ (Rat.ne_of_gt (castpos h))
    simp only [C]
    rw [Rat.mul_assoc, e, Rat.mul_one]; exact Rat.le_refl

/-- entropy of the partition u, as `Count.level` -/
def ent (is : List ι) (bs : List β) (w : ι → Rat) (u : ι → β) (n : Nat) : Rat :=
  total bs fun b => atom n (merge is u w b)

omit nn in
theorem ent_norm (hu : bs.Nodup) (u : ι → β) (lu : ∀ x ∈ is, u x ∈ bs) (n : Nat) (hn : 0 < n) :
    ent is bs w u n * norm n = total is (fun x => w x * series (merge is u w (u x)) n) := by
  rw [labels_total hu u lu (fun b => series (merge is u w b) n)]
  unfold ent
  rw [Rat.mul_comm, ← total_mul]
  apply total_same
  intro b _
  rw [Rat.mul_comm, atom_mul n hn]

theorem step (hu : bs.Nodup) (one : total is w = 1) (u v : ι → β)
    (lu : ∀ x ∈ is, u x ∈ bs) (lv : ∀ x ∈ is, v x ∈ bs) (a b : β → Nat)
    (pa : ∀ x ∈ is, 0 < w x → 0 < a (u x)) (pb : ∀ x ∈ is, 0 < w x → 0 < b (v x))
    (kids : ∀ c ∈ bs, sm (bs.filter fun d => decide (∃ x ∈ is, 0 < w x ∧ u x = d ∧ v x = c)) a ≤ b c) :
    Below (fun n => ent is bs w u n * norm n + W is w (fun x => a (u x)) n)
      (fun n => ent is bs w v n * norm n + W is w (fun x => b (v x)) n) := by
  let F : ι → Rat := fun x => w x * ((merge is v w (v x) * ((b (v x) : Nat):Rat)⁻¹) *
      ((merge is u w (u x))⁻¹ * ((a (u x) : Nat):Rat)))
  have letter : ∀ x ∈ is, Below
      (fun n => w x * series (merge is u w (u x)) n + w x * lg (a (u x)) n)
      (fun n => (w x * series (merge is v w (v x)) n + w x * lg (b (v x)) n) + (F x - w x)) := by
    intro x hx
    by_cases h : 0 < w x
    · let p := merge is u w (u x)
      let q := merge is v w (v x)
      have pp : 0 < p := by have : w x ≤ p := merge_ge nn u hx; grind
      have qp : 0 < q := by have : w x ≤ q := merge_ge nn v hx; grind
      have pl : p ≤ 1 := (merge_range is u w nn (by rw [one]; exact Rat.le_refl) _).2
      have ql : q ≤ 1 := (merge_range is v w nn (by rw [one]; exact Rat.le_refl) _).2
      have ia := inv_range (pa x hx h)
      have ib := inv_range (pb x hx h)
      let X := p * ((a (u x) : Nat):Rat)⁻¹
      let Y := q * ((b (v x) : Nat):Rat)⁻¹
      have Xp : 0 < X := Rat.mul_pos pp ia.1
      have Yp : 0 < Y := Rat.mul_pos qp ib.1
      have Xl : X ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_right pl (Rat.le_of_lt ia.1); grind
      have Yl : Y ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_right ql (Rat.le_of_lt ib.1); grind
      have ix := Rat.inv_pos.mpr Xp
      have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt Xp)
      have t := (tangent Xp Xl Yp Yl).scale (x := w x * X⁻¹) (Rat.mul_nonneg (nn x hx) (Rat.le_of_lt ix))
      have s1 := ((product_same pp pl ia.1 ia.2).2.scale (nn x hx))
      have s2 := ((product_same qp ql ib.1 ib.2).1.scale (nn x hx)).add
        (Same.refl (fun _ => F x - w x)).1
      have eF : F x = w x * (Y * X⁻¹) := by
        simp only [F, X, Y, p, q]
        rw [Rat.inv_mul_rev, Rat.inv_inv, Rat.mul_comm (((a (u x) : Nat):Rat))]
      refine ((below ?_).trans (s1.trans ((below ?_).trans (t.trans (below ?_))))).trans (s2.trans (below ?_))
      · intro n _; show w x * series p n + _ ≤ _; simp only [lg]; grind
      · intro n _
        show w x * series X n ≤ w x * X⁻¹ * (X * series X n)
        have : w x * X⁻¹ * (X * series X n) = w x * series X n := by grind
        rw [this]; exact Rat.le_refl
      · intro n _
        show w x * X⁻¹ * (X * series Y n + (Y-X)) ≤ w x * series Y n + (F x - w x)
        have : w x * X⁻¹ * (X * series Y n + (Y-X)) = w x * series Y n + (F x - w x) := by
          rw [eF]; grind
        rw [this]; exact Rat.le_refl
      · intro n _; show w x * (series q n + _) + _ ≤ w x * series q n + _ + _; simp only [lg]; grind
    · have z : w x = 0 := by have := nn x hx; grind
      apply below; intro n _
      simp only [F, z, Rat.zero_mul]; decide +kernel
  have s := below_total is _ _ letter
  refine (below ?_).trans (s.trans (below ?_))
  · intro n hn
    rw [ent_norm hu u lu n hn, total_add]; exact Rat.le_refl
  · intro n hn
    rw [ent_norm hu v lv n hn, total_add, total_add, total_sub]
    have := ratio_sum nn hu u v lu lv a b kids
    show _ + (total is F - _) ≤ _
    have : total is F ≤ total is w := this
    unfold W
    grind
end

end Count
