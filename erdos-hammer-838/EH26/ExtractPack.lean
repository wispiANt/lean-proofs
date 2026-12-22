module

public import EH26.ExtractEntropy

/-! Fit a rational support on at most k rows into the k slots per
retained type. Extra slots are assigned zero weight and zero free mass. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt
open scoped Classical

def readRow (A : Nat → Code) (p : Point) (i : Nat) : Row := ⟨A i,p.law i⟩

private theorem fit (k : Nat) (A : Nat → Code) (R : Nat → Row) (v : Nat → Rat)
    (js is : List Nat) (u : is.Nodup)
    (ok : ∀ i ∈ is, A i ∈ Code.codes k (cap k))
    (valid : ∀ j ∈ js, (R j).Valid k) (pos : ∀ j ∈ js, 0 ≤ v j)
    (enough : ∀ a, (js.map (Row.code ∘ R)).count a ≤ (is.map A).count a) :
    ∃ p : Point, (∀ i ∈ is, 0 ≤ p.w i ∧ (readRow A p i).Valid k) ∧
      (∀ i, i ∉ is → p.w i = 0 ∧ p.law i = fun _ => 0) ∧
      ∀ f : Row → Rat, weighted is p.w (f ∘ readRow A p) = weighted js v (f ∘ R) := by
  induction js generalizing is with
  | nil =>
    refine ⟨⟨fun _ => 0,fun _ _ => 0⟩,?_,fun _ _ => ⟨rfl,rfl⟩,?_⟩
    · intro i hi
      exact ⟨Rat.le_refl,ok _ hi,⟨fun _ _ => Rat.le_refl,by change total _ (fun _ => 0) ≤ 1; rw [total_const,Rat.mul_zero]; decide,
        fun _ _ => rfl⟩,by simp [readRow]⟩
    · intro f; simp [weighted,total_const,total]
  | cons j js ih =>
    have e := enough (R j).code
    simp only [List.map_cons,Function.comp_apply,List.count_cons_self] at e
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) e))
    have room (a : Code) : (js.map (Row.code ∘ R)).count a ≤ ((is.erase i).map A).count a := by
      have b := enough a
      have c := ((List.perm_cons_erase hi).map A).count_eq a
      simp only [List.map_cons,Function.comp_apply,eq] at b c
      rw [c] at b
      simp only [List.count_cons] at b
      omega
    obtain ⟨q,hq,off,t⟩ := ih (is.erase i) (u.erase _) (fun l hl => ok _ (List.erase_subset hl))
      (fun l hl => valid _ (by simp [hl])) (fun l hl => pos _ (by simp [hl])) room
    let p : Point := ⟨fun x => if x = i then v j else q.w x,
      fun x => if x = i then (R j).law else q.law x⟩
    have at_i : readRow A p i = R j := by simp [readRow,p,eq]
    have away (x) (hx : x ≠ i) : p.w x = q.w x ∧ p.law x = q.law x ∧
        readRow A p x = readRow A q x := by simp [readRow,p,hx]
    refine ⟨p,?_,?_,?_⟩
    · intro x hx
      by_cases a : x = i
      · subst x; rw [at_i]; exact ⟨by simpa [p] using pos j (by simp),valid j (by simp)⟩
      · rw [(away _ a).1,(away _ a).2.2]
        exact hq x (u.mem_erase_iff.mpr ⟨a,hx⟩)
    · intro x hx
      have a := away x (by grind)
      rw [a.1,a.2.1]
      exact off _ (fun h => hx (List.erase_subset h))
    · intro f
      rw [← show v j * f (R j) + weighted js v (f ∘ R) = weighted (j :: js) v (f ∘ R) from rfl,
        ← t]
      unfold weighted
      rw [Compress.total_perm _ (List.perm_cons_erase hi),total]
      simp only [Function.comp_apply,at_i,show p.w i = v j from if_pos rfl]
      apply congrArg (v j * f (R j) + ·)
      apply Compress.total_eq
      intro x hx
      have a := away x (u.mem_erase_iff.mp hx).1
      rw [a.1,a.2.2]

theorem entries (u : Family) : u.menu.d.entries.map u.entry = u.slots := by
  change (List.range u.slots.length).map u.entry = u.slots
  apply List.ext_getElem (by simp)
  intro i h h'
  rw [List.getElem_map, List.getElem_range, Family.entry,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']
  rfl

theorem pack {k : Nat} {u : Family} (hu : u ∈ Family.all k) (R : Nat → Row) (v : Nat → Rat)
    (js : List Nat) (len : js.length ≤ k) (valid : ∀ j ∈ js, (R j).Valid k)
    (ok : ∀ j ∈ js, (R j).code ∈ u.types) (pos : ∀ j ∈ js, 0 ≤ v j)
    (mass : total js v ≤ 1) :
    ∃ p, u.menu.Domain p ∧ ∀ f : Row → Rat,
      weighted u.menu.d.entries p.w (f ∘ readRow u.entry p) = weighted js v (f ∘ R) := by
  obtain ⟨rfl,sub,_⟩ := (Family.all_iff _ _).mp hu
  have room (a : Code) :
      (js.map (Row.code ∘ R)).count a ≤ (u.menu.d.entries.map u.entry).count a := by
    by_cases h : a ∈ js.map (Row.code ∘ R)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have s : (List.replicate u.k (R j).code).Sublist u.slots := by
        obtain ⟨x,y,eq⟩ := List.mem_iff_append.mp (ok j hj)
        rw [Family.slots,eq,List.flatMap_append,List.flatMap_cons]
        exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)
      rw [entries]
      have b := s.count_le (R j).code
      rw [List.count_replicate_self] at b
      exact Nat.le_trans List.count_le_length (by rw [List.length_map]; exact Nat.le_trans len b)
    · simp [List.count_eq_zero_of_not_mem h]
  obtain ⟨p,hp,off,t⟩ := fit _ u.entry R v js u.menu.d.entries (u.regular hu).entries
    (fun i hi => sub.subset (u.entry_mem i (List.mem_range.mp hi))) valid pos room
  have eq := t (fun _ => 1)
  simp only [Function.comp_def,Compress.constant_row] at eq
  exact ⟨p,⟨⟨fun i hi => (hp i hi).1,eq.symm ▸ mass,fun i hi => (off i hi).1⟩,
    fun i hi => (hp i hi).2.2,fun i hi => (off i hi).2⟩,t⟩

end EH26.Extract
