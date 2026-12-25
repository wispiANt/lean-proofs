module

public import Shen.Structure.Staircase.Pattern
public import Shen.Structure.Balance.Turn

/-! Repair opposite pairs by two successive choices of representatives.
A single global choice of side on the row axis suffices for the cost bound. -/

@[expose] public section
namespace BrualdiShen.Staircase
open Finset Restore
variable {m n : ℕ} {B : Board m n}

def side (p : Pairs m) (i : Fin m) : Bool := decide (i < p.mate i)

theorem side_mate (p : Pairs m) (i : Fin m) : side p (p.mate i) = !(side p i) := by
  rcases lt_or_gt_of_ne (p.free i) with h | h
  · simp [side,p.inv i,h,not_lt_of_ge h.le]
  simp [side,p.inv i,h,not_lt_of_ge h.le]

def restoreRows (B : Board m n) (p : Pairs m) (b : Bool) : Board m n :=
  fun i x => if side p i = b then B i x else -B (p.mate i) x

theorem restore_mate (B : Board m n) (p : Pairs m) (b : Bool) (i : Fin m) (x : Fin n) :
    restoreRows B p b (p.mate i) x = -restoreRows B p b i x := by
  simp only [restoreRows,side_mate,p.inv i]
  cases side p i <;> cases b <;> simp

theorem restore_sign (hs : ∀ i x, IsSign (B i x)) (p : Pairs m) (b : Bool)
    (i : Fin m) (x : Fin n) : IsSign (restoreRows B p b i x) := by
  unfold restoreRows
  split
  · exact hs i x
  rcases hs (p.mate i) x with h | h <;> simp [h,IsSign]

theorem restore_chain (h : SignedStaircase B) (p : Pairs m) (b : Bool) :
    SignedStaircase (restoreRows B p b) := by
  obtain ⟨r,c,hr,hc,h⟩ := h
  let R := fun i => if side p i = b then r i else -r (p.mate i)
  let repr := fun i => if side p i = b then i else p.mate i
  have hr' (i) : IsSign (R i) := by
    dsimp [R]
    split
    · exact hr i
    rcases hr (p.mate i) with e | e <;> simp [e,IsSign]
  have eq (i x) : R i * restoreRows B p b i x * c x =
      r (repr i) * B (repr i) x * c x := by
    by_cases e : side p i = b <;> simp [R,repr,restoreRows,e]
  refine ⟨R,c,hr',hc,?_⟩
  intro x y
  simp only [Set.subset_def,Set.mem_ofPred_eq,eq]
  rcases h x y with hx | hx
  · exact .inl fun i hi => hx (a := repr i) hi
  exact .inr fun i hi => hx (a := repr i) hi

theorem edit_sum (A B : Board m n) :
    edits A B = ∑ i, ∑ x, if A i x ≠ B i x then 1 else 0 := by
  simp only [edits,card_filter,Fintype.sum_prod_type]

theorem edit_transpose (A B : Board m n) :
    edits (transpose A) (transpose B) = edits A B := by
  simp only [edit_sum,transpose]
  rw [sum_comm]
  rfl

theorem mate_sum {α : Type*} [AddCommMonoid α] (p : Pairs m) (f : Fin m → α) :
    ∑ i, f (p.mate i) = ∑ i, f i :=
  Equiv.sum_comp p.inv.toPerm f

/-- Exactly one edit is made in an agreeing pair. The count on the right
counts each agreement from both of its endpoints. -/
theorem restore_cost (hs : ∀ i x, IsSign (B i x)) (p : Pairs m) (b : Bool) :
    2 * edits B (restoreRows B p b) =
      ∑ i, ∑ x, if B i x = B (p.mate i) x then 1 else 0 := by
  let f := fun i x => if B i x ≠ restoreRows B p b i x then (1:ℕ) else 0
  have cell (i x) : f i x + f (p.mate i) x =
      if B i x = B (p.mate i) x then 1 else 0 := by
    cases b <;> rcases Bool.eq_false_or_eq_true (side p i) with d | d <;>
      rcases hs i x with h | h <;> rcases hs (p.mate i) x with e | e <;>
        simp [f,restoreRows,side_mate,p.inv i,d,h,e]
  rw [edit_sum,two_mul]
  calc
    _ = (∑ i, ∑ x, f i x) + ∑ i, ∑ x, f (p.mate i) x := by
      rw [mate_sum p (fun i => ∑ x, f i x)]
    _ = _ := by simp only [← sum_add_distrib,cell]

def colAgreements (B : Board m n) (q : Pairs n) : ℕ :=
  ∑ i, ∑ x, if B i x = B i (q.mate x) then 1 else 0

/-- Averaging the two global choices of row representatives preserves the
column agreement sum. No independence among the row pairs is needed. -/
theorem choose_side (B : Board m n) (p : Pairs m) (q : Pairs n) :
    ∃ b, colAgreements (restoreRows B p b) q ≤ colAgreements B q := by
  let f := fun (D : Board m n) i x => if D i x = D i (q.mate x) then (1:ℕ) else 0
  have cell (i x) :
      f (restoreRows B p false) i x + f (restoreRows B p true) i x =
      f B i x + f B (p.mate i) x := by
    rcases Bool.eq_false_or_eq_true (side p i) with d | d <;>
      simp [f,restoreRows,d,add_comm]
  have he : colAgreements (restoreRows B p false) q + colAgreements (restoreRows B p true) q =
      colAgreements B q + colAgreements B q := by
    calc
      _ = (∑ i, ∑ x, f B i x) + ∑ i, ∑ x, f B (p.mate i) x := by
        unfold colAgreements
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => cell i x
      _ = _ := by rw [mate_sum p (fun i => ∑ x, f B i x)]; rfl
  by_cases h : colAgreements (restoreRows B p false) q ≤ colAgreements B q
  · exact ⟨false,h⟩
  exact ⟨true,by omega⟩

theorem paired_balance {D : Board m n} (hs : ∀ i x, IsSign (D i x))
    (p : Pairs m) (q : Pairs n)
    (hr : ∀ i x, D (p.mate i) x = -D i x)
    (hc : ∀ i x, D i (q.mate x) = -D i x) : Balanced D ∧ Paired D := by
  refine ⟨⟨hs,?_,?_⟩, ⟨p.mate,p.inv,p.free,hr⟩, ⟨q.mate,q.inv,q.free,hc⟩⟩
  · intro i
    have he := mate_sum q (D i)
    simp only [hc,sum_neg_distrib] at he
    omega
  intro x
  have he := mate_sum p (fun i => D i x)
  simp only [hr,sum_neg_distrib] at he
  omega

theorem repair (hs : ∀ i x, IsSign (B i x)) (h : SignedStaircase B)
    (p : Pairs m) (q : Pairs n) (M : ℕ)
    (hr : (∑ i, ∑ x, if B i x = B (p.mate i) x then 1 else 0 : ℕ) ≤ 2*M)
    (hc : (∑ i, ∑ x, if B i x = B i (q.mate x) then 1 else 0 : ℕ) ≤ 2*M) :
    ∃ D, Balanced D ∧ Paired D ∧ SignedStaircase D ∧ edits B D ≤ 2*M := by
  obtain ⟨b,hb⟩ := choose_side B p q
  let C := restoreRows B p b
  let D := transpose (restoreRows (transpose C) q false)
  have hsC : ∀ i x, IsSign (C i x) := restore_sign hs p b
  have hsCt : ∀ x i, IsSign (transpose C x i) := fun x i => hsC i x
  have hsD : ∀ i x, IsSign (D i x) := fun i x => restore_sign hsCt q false x i
  have hrD (i x) : D (p.mate i) x = -D i x := by
    have e (y) : C (p.mate i) y = -C i y := restore_mate B p b i y
    by_cases d : side q x = false <;> simp [D,transpose,restoreRows,d,e]
  have hcD (i x) : D i (q.mate x) = -D i x := restore_mate (transpose C) q false x i
  obtain ⟨bal,paired⟩ := paired_balance hsD p q hrD hcD
  have chain : SignedStaircase D :=
    Restore.trans (restore_chain (Restore.trans (restore_chain h p b)) q false)
  refine ⟨D,bal,paired,chain,(edits_triangle B C D).trans ?_⟩
  have first : 2 * edits B C ≤ 2*M := (restore_cost hs p b).le.trans hr
  have second : 2 * edits C D ≤ 2*M := by
    rw [← edit_transpose C D]
    change 2 * edits (transpose C) (restoreRows (transpose C) q false) ≤ _
    rw [restore_cost hsCt, sum_comm]
    exact hb.trans hc
  omega

end BrualdiShen.Staircase
