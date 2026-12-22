module

public import Erdos838.Entropy

/-!
Rational support reduction for a nonnegative combination of finitely many
columns with one constant row. It preserves all row sums and can only
decrease an extra, fixed, linear charge. No choice of atom or grid needed.
-/

@[expose] public section
namespace EH26.Compress
open Erdos838.Core

theorem total_eq {α : Type} {is : List α} {f g : α → Rat}
    (h : ∀ i ∈ is, f i = g i) : total is f = total is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [total, total, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem total_perm {α : Type} {is js : List α} (f : α → Rat) (h : is.Perm js) :
    total is f = total js f := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [total, total, ih]
  | swap => simp only [total]; grind
  | trans _ _ a b => exact a.trans b

variable {is : List Nat} {d : Nat → Rat}

private theorem peel (a : Nat) (ha : a ∈ is) (u : is.Nodup)
    (D : Nat → Rat) (x : Rat) (f : Nat → Rat) :
    weighted is (fun i => if i = a then x else D i) f =
      x * f a + weighted (is.erase a) D f := by
  unfold weighted
  rw [total_perm _ (List.perm_cons_erase ha),total]
  simp only
  refine congrArg (x * f a + ·) (total_eq ?_)
  intro i hi
  rw [if_neg ((u.mem_erase_iff.mp hi).1)]

private theorem eliminate (I : List Nat) (w f g : Nat → Rat) (r : Rat) :
    weighted I w (fun i => f i - r * g i) = weighted I w f - r * weighted I w g := by
  unfold weighted
  rw [← total_mul, ← total_sub]
  apply total_eq
  intro i _
  grind

/-- A dependence over the rationals, by eliminating one variable and one
row at a time. The empty last row may be discarded. -/
theorem kernel (n : Nat) (A : Nat → Nat → Rat) (u : is.Nodup) (h : n < is.length) :
    ∃ d : Nat → Rat, (∃ i ∈ is, d i ≠ 0) ∧ ∀ j < n, weighted is d (A j) = 0 := by
  induction n generalizing A is with
  | zero =>
    exact ⟨fun _ => 1, by cases is <;> simp_all, fun _ hj => False.elim (by omega)⟩
  | succ n ih =>
    by_cases hex : ∃ a ∈ is, A n a ≠ 0
    · obtain ⟨a,ha,hp⟩ := hex
      let B := fun j i => A j i - (A j a / A n a) * A n i
      obtain ⟨d,⟨i,hi,hv⟩,hd⟩ := ih (is := is.erase a) B (u.erase a)
        (by rw [List.length_erase_of_mem ha]; omega)
      let t := -(weighted (is.erase a) d (A n) / A n a)
      obtain ⟨hne,hin⟩ := u.mem_erase_iff.mp hi
      refine ⟨fun i => if i = a then t else d i, ⟨i,hin,by simpa only [if_neg hne] using hv⟩,?_⟩
      intro j hj
      rw [peel a ha u]
      have e := Rat.div_mul_cancel (a := weighted (is.erase a) d (A n)) hp
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | ht
      · unfold t
        grind
      · have z := hd j ht
        unfold B at z
        rw [eliminate] at z
        unfold t
        generalize weighted (is.erase a) d (A n) = X at *
        have f : X / A n a * A j a = A j a / A n a * X := by
          simp only [Rat.div_def]
          grind
        grind
    · obtain ⟨d,hd,H⟩ := ih A u (by omega)
      refine ⟨d,hd,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | ht
      · unfold weighted
        rw [total_eq (g := fun _ => 0) (by
          intro i hi
          rw [show A j i = 0 by grind, Rat.mul_zero]),total_const,Rat.mul_zero]
      · exact H j ht

theorem constant_row (w : Nat → Rat) (I : List Nat) :
    weighted I w (fun _ => 1) = total I w := by simp [weighted]

private theorem positive_of_balanced (z : total is d = 0) (h : ∃ i ∈ is, d i ≠ 0) :
    ∃ i ∈ is, 0 < d i := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨i,hi,hn⟩ := h
  have b := total_le (is.erase i) d (fun _ => 0)
    (fun j hj => by have := List.erase_subset hj; grind)
  rw [total_const, Rat.mul_zero] at b
  rw [total_perm _ (List.perm_cons_erase hi), total] at z
  grind

private theorem orient (n : Nat) (A : Nat → Nat → Rat) (cost : Nat → Rat)
    (hn : 0 < n) (h0 : A 0 = fun _ => 1) (u : is.Nodup) (h : n < is.length) :
    ∃ d : Nat → Rat, (∃ i ∈ is, 0 < d i) ∧ (∀ j < n, weighted is d (A j) = 0) ∧
      0 ≤ weighted is d cost := by
  obtain ⟨d,⟨i,hi,hnz⟩,hd⟩ := kernel n A u h
  have a := hd 0 hn
  rw [h0,constant_row] at a
  by_cases b : 0 ≤ weighted is d cost
  · exact ⟨d,positive_of_balanced a ⟨i,hi,hnz⟩,hd,b⟩
  · let e := fun i => (-1 : Rat) * d i
    have neg : ∀ f, weighted is e f = (-1 : Rat) * weighted is d f := by
      intro f
      unfold weighted e
      rw [← total_mul]
      apply total_eq
      intro k _
      grind
    refine ⟨e,positive_of_balanced ?_ ⟨i,hi,by unfold e; grind⟩,?_,?_⟩
    · unfold e
      rw [total_mul,a,Rat.mul_zero]
    · intro j hj
      rw [neg,hd j hj,Rat.mul_zero]
    · rw [neg]
      grind

private theorem choose_min (I : List Nat) (F : Nat → Rat) (P : Nat → Prop)
    (h : ∃ i ∈ I, P i) :
    ∃ a ∈ I, P a ∧ ∀ i ∈ I, P i → F a ≤ F i := by
  induction I with
  | nil => simp at h
  | cons i I ih =>
    by_cases b : ∃ j ∈ I, P j
    · obtain ⟨a,ha,hp,l⟩ := ih b
      by_cases e : P i ∧ F i ≤ F a
      · refine ⟨i,by simp,e.1,?_⟩
        intro j hj hq
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Rat.le_refl
        · exact Rat.le_trans e.2 (l j hj hq)
      · refine ⟨a,by simp [ha],hp,?_⟩
        intro j hj hq
        rcases List.mem_cons.mp hj with rfl | hj
        · grind
        · exact l j hj hq
    · refine ⟨i,by simp,by grind,?_⟩
      intro j hj hq
      grind

private theorem step (w : Nat → Rat) (hw : ∀ i ∈ is, 0 ≤ w i)
    (hd : ∃ i ∈ is, 0 < d i) :
    ∃ a ∈ is, ∃ t : Rat, 0 ≤ t ∧ w a - t * d a = 0 ∧ ∀ i ∈ is, 0 ≤ w i - t * d i := by
  obtain ⟨a,ha,hp,l⟩ := choose_min is (fun i => w i / d i) (fun i => 0 < d i) hd
  have hz : 0 ≤ w a / d a := Rat.mul_nonneg (hw a ha) (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  refine ⟨a,ha,w a / d a,hz,by rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]; grind,?_⟩
  intro i hi
  by_cases h : 0 < d i
  · have v := Rat.mul_le_mul_of_nonneg_right (l i hi h) (Rat.le_of_lt h)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h)] at v
    grind
  · have v := Rat.mul_le_mul_of_nonneg_left (show d i ≤ 0 by grind) hz
    have := hw i hi
    grind

private theorem reduced (a : Nat) (ha : a ∈ is) (w d f : Nat → Rat) (t : Rat)
    (e : w a - t * d a = 0) :
    weighted (is.erase a) (fun i => w i - t * d i) f =
      weighted is w f - t * weighted is d f := by
  have h : weighted is (fun i => w i - t * d i) f = weighted is w f - t * weighted is d f := by
    unfold weighted
    rw [← total_mul,← total_sub]
    apply total_eq
    intro i _
    grind
  rw [← h]
  unfold weighted
  rw [total_perm _ (List.perm_cons_erase ha),total]
  simp only [e,Rat.zero_mul,Rat.zero_add]

/-- Drop one slot at a time, preserving mass, the other n-1 rows and a
non-increasing cost. Returned weights are rational on a sublist. -/
theorem reduce {is : List Nat} (n : Nat) (A : Nat → Nat → Rat) (cost w : Nat → Rat)
    (hn : 0 < n) (h0 : A 0 = fun _ => 1) (u : is.Nodup) (hw : ∀ i ∈ is, 0 ≤ w i) :
    ∃ js : List Nat, js.Sublist is ∧ js.length ≤ n ∧
      ∃ v : Nat → Rat, (∀ i ∈ js, 0 ≤ v i) ∧
        (∀ j < n, weighted js v (A j) = weighted is w (A j)) ∧
        weighted js v cost ≤ weighted is w cost := by
  by_cases ok : is.length ≤ n
  · exact ⟨is,List.Sublist.refl _,ok,w,hw,fun _ _ => rfl,Rat.le_refl⟩
  · obtain ⟨d,hd,hA,hc⟩ := orient n A cost hn h0 u (Nat.lt_of_not_ge ok)
    obtain ⟨a,ha,t,ht,hz,hl⟩ := step w hw hd
    let w' := fun i => w i - t * d i
    obtain ⟨js,hs,hlen,v,hv,hrow,hcost⟩ :=
      reduce (is := is.erase a) n A cost w' hn h0 (u.erase a) (fun i hi => hl i (List.erase_subset hi))
    refine ⟨js,hs.trans List.erase_sublist,hlen,v,hv,?_,?_⟩
    · intro j hj
      rw [hrow j hj,show weighted (is.erase a) w' (A j) = _ from reduced a ha w d _ t hz,
        hA j hj,Rat.mul_zero]
      grind
    · refine Rat.le_trans hcost ?_
      rw [show weighted (is.erase a) w' cost = _ from reduced a ha w d _ t hz]
      have := Rat.mul_nonneg ht hc
      grind
termination_by is.length
decreasing_by rw [List.length_erase_of_mem ha]; omega

end EH26.Compress
