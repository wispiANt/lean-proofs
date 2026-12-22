module

public import EH25.OptTheorem
public import EH26.CompressSupport

/-!
Support reduction directly for the rational objective. One row is
the total weight. Stages 1,...,k-1 give the others, because charges from
the top stage on equal S, including the special index 0 used for S.
-/

@[expose] public section
namespace EH26.Compress
open Erdos838.Core EH25.Opt

/-- Only the entries at retained slots have weights and laws. -/
structure Pack where
  family : Family
  keep : List Nat

def Pack.menu (b : Pack) : Menu :=
  { b.family.menu with d := { b.family.menu.d with entries := b.keep } }

def Pack.sample (b : Pack) (p : Point) (h : Rat → Rat) := b.menu.d.sample h p

variable {a : Family} {k : Nat} {p : Point} {h : Rat → Rat}

private theorem constant_block (x : Code) (hx : x.Legal k (cap k)) (j : Nat)
    (hj : k ≤ j + 1) (y : Option Nat) (hy : Code.rank y ≤ x.last) :
    x.prior j y = none := by
  have e := x.same_block (Nat.zero_le (Code.rank y)) j
  have u := (x.edge_le (Nat.zero_le (Code.rank y)) j).mpr (by
    intro i _ hi
    have := (hx.2 i (by omega)).2
    omega)
  rw [Code.prior, ← e.mpr u]
  rfl

private theorem collapse (ha : a ∈ Family.all k) (hp : a.menu.Domain p)
    (i : Nat) (hi : i ∈ a.menu.d.entries)
    (j : Nat) (hj : k ≤ j + 1) (hz : h 0 = 0) (ho : h 1 = 0) :
    a.menu.d.priorH h p j i = 0 := by
  let I := a.menu.d.letters
  let P := padded I
  let x := pad I (p.law i)
  let g := a.menu.d.prior i j
  have legal : (a.entry i).Legal k (cap k) :=
    ((Code.codes_iff _ _ _).mp (((Family.all_iff k a).mp ha).2.1.subset
      (a.entry_mem i (List.mem_range.mp hi)))).1
  have single : ∀ y ∈ P, x y ≠ 0 → g y = none := by
    intro y hy hy'
    apply constant_block _ legal j hj
    cases y with
    | none => exact Nat.zero_le _
    | some l =>
      have hl : l ∈ I := by simpa [P,padded] using hy
      have ok := List.all_eq_true.mp (hp.2.1 i hi).2 l hl
      change (decide (l < (a.entry i).last) || decide (p.law i l = 0)) = true at ok
      change p.law i l ≠ 0 at hy'
      simp [hy'] at ok
      exact ok
  have mass : ∀ y : Option Nat, merge P g x y = if y = none then 1 else 0 := by
    intro y
    unfold merge
    split
    · next ey =>
      rw [← show total P x = 1 from pad_total I _]
      apply total_eq
      intro z hz'
      by_cases e : x z = 0
      · simp [e]
      · simp [ey,single z hz' e]
    · next ey =>
      rw [total_eq (g := fun _ => 0) (by
        intro z hz'
        by_cases e : x z = 0
        · simp [e]
        · simp [single z hz' e,Ne.symm ey]),total_const,Rat.mul_zero]
  unfold Design.priorH
  split
  · rfl
  · change entropy P h (merge P g x) = 0
    unfold entropy
    rw [total_eq (g := fun _ => 0) (by
      intro y _
      rw [mass]
      split <;> assumption),total_const,Rat.mul_zero]

/-- The new assignment keeps each retained law exactly as it was. -/
theorem sparse_menu (ha : a ∈ Family.all k) (hk : 2 ≤ k)
    (hp : a.menu.Domain p) (hz : h 0 = 0) (ho : h 1 = 0) :
    ∃ js : List Nat, js.Sublist a.menu.d.entries ∧ js.length ≤ k ∧
      ∃ q : Point, (Pack.mk a js).menu.Domain q ∧ (∀ i ∈ js, q.law i = p.law i) ∧
        total js q.w = total a.menu.d.entries p.w ∧
        (Pack.mk a js).menu.d.charge h q = a.menu.d.charge h p ∧
        ((Pack.mk a js).sample q h).N ≤ (a.menu.d.sample h p).N := by
  let F := a.menu.d.suffixH h p
  let A : Nat → Nat → Rat := fun j => if j = 0 then fun _ => 1 else F j
  let w := a.menu.d.charge h p
  let C := fun i => (a.menu.d.chains i).cost w
  obtain ⟨js,s,len,v,hv,rows,bill⟩ := reduce k A C p.w (by omega) (by simp [A])
    (a.regular ha).entries hp.1.1
  have m := rows 0 (by omega)
  simp only [A,if_pos rfl,constant_row] at m
  let q : Point := ⟨fun i => if i ∈ js then v i else 0,
                     fun i => if i ∈ js then p.law i else fun _ => 0⟩
  have wq : ∀ i ∈ js, q.w i = v i := fun i hi => if_pos hi
  have lq : ∀ i ∈ js, q.law i = p.law i := fun i hi => if_pos hi
  have mq := (total_eq wq).trans m
  let b := Pack.mk a js
  have legal : b.menu.Domain q := by
    refine ⟨⟨fun i hi => ?_, (by rw [show total b.menu.d.entries q.w = _ from mq]; exact hp.1.2.1),
      fun i hi => if_neg hi⟩,fun i hi => ?_,fun i hi => if_neg hi⟩
    · rw [wq i hi]
      exact hv i hi
    · rw [lq i hi]
      exact hp.2.1 i (s.subset hi)
  have qcharge : ∀ j, b.menu.d.charge h q j = weighted js v (F j) := by
    intro j
    apply total_eq
    intro i hi
    dsimp only [Design.suffixH,Design.finalH,Design.priorH]
    rw [wq i hi,lq i hi]
    rfl
  have full : ∀ j (i : Nat), k ≤ j + 1 → i ∈ a.menu.d.entries → F j i = F 0 i := by
    intro j i hj hi
    unfold F Design.suffixH
    rw [collapse ha hp i hi j hj hz ho]
    rfl
  have eq : b.menu.d.charge h q = w := by
    funext j
    rw [qcharge]
    change weighted js v (F j) = weighted a.menu.d.entries p.w (F j)
    let r := if 0 < j ∧ j < k then j else k-1
    have hr : 0 < r ∧ r < k := by unfold r; split <;> omega
    have g : ∀ i ∈ a.menu.d.entries, F j i = A r i := by
      intro i hi
      rw [show A r = F r from if_neg (by omega)]
      unfold r
      split
      · rfl
      · rw [full (k-1) i (by omega) hi]
        by_cases hj : j = 0
        · rw [hj]
        · exact full j i (by omega) hi
    exact (total_eq (f := fun i => v i * F j i) (fun i hi =>
      congrArg (v i * ·) (g i (s.subset hi)))).trans
      ((rows r hr.2).trans (total_eq (fun i hi => congrArg (p.w i * ·) (g i hi).symm)))
  refine ⟨js,s,len,q,legal,lq,mq,eq,?_⟩
  change weighted js q.w (fun i => (a.menu.d.chains i).cost (b.menu.d.charge h q)) ≤
    weighted a.menu.d.entries p.w C
  rw [eq]
  have e : weighted js q.w C = weighted js v C := total_eq (fun i hi => congrArg (· * C i) (wq i hi))
  exact e.symm ▸ bill

end EH26.Compress
