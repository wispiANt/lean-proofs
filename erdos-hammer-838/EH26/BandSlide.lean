module

public import EH26.BandShift

/-! Translation of a subprobability on a common integer grid.
Sliding h atoms to the right loses at most h atoms at the end.
The second projection is a sublist, giving domination directly. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Core
variable {α β : Type}

def slide (ys : List α) (h : Nat) := (ys.take (ys.length-h)).zip (ys.drop h)

theorem slide_length (ys : List α) (h : Nat) : (slide ys h).length = ys.length-h := by
  simp [slide,Nat.min_eq_left (Nat.sub_le ..)]

theorem slide_fst (ys : List α) (h : Nat) :
    (slide ys h).map Prod.fst = ys.take (ys.length-h) :=
  List.map_fst_zip (by simp [Nat.min_eq_left (Nat.sub_le ..)])

theorem slide_snd (ys : List α) (h : Nat) :
    (slide ys h).map Prod.snd = ys.drop h :=
  List.map_snd_zip (by simp [Nat.min_eq_left (Nat.sub_le ..)])

theorem belongs {ys : List α} {h : Nat} {x y : α} (p : (x,y) ∈ slide ys h) :
    x ∈ ys ∧ y ∈ ys := by
  obtain ⟨a,b⟩ := List.of_mem_zip p
  exact ⟨(List.take_sublist ..).subset a,(List.drop_sublist ..).subset b⟩

theorem map_total (xs : List α) (f : α → β) (g : β → Rat) :
    total xs (fun x => g (f x)) = total (xs.map f) g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,total,ih]

theorem sub_total {xs ys : List α} {f : α → Rat} (s : xs.Sublist ys) (p : ∀ x ∈ ys, 0 ≤ f x) :
    total xs f ≤ total ys f := by
  induction s with
  | slnil => exact Rat.le_refl
  | cons x _ ih =>
    have := p x (by simp)
    specialize ih (fun y hy => p y (by simp [hy]))
    rw [total]; grind
  | cons_cons x _ ih =>
    specialize ih (fun y hy => p y (by simp [hy]))
    rw [total,total]; grind

theorem slide_sum {ys : List α} (h : Nat) (f : α → Rat) (M : Rat) (p : 0 ≤ M)
    (b : ∀ x ∈ ys, 0 ≤ f x ∧ f x ≤ M) :
    total (slide ys h) (fun z => f z.2 - f z.1) ≤ (h:Rat)*M := by
  rw [total_sub,map_total _ Prod.snd,map_total _ Prod.fst,slide_fst,slide_snd]
  have a := sub_total (List.drop_sublist h ys) (fun x hx => (b x hx).1)
  have e : total (ys.take (ys.length-h)) f + total (ys.drop (ys.length-h)) f = total ys f := by
    rw [← EH25.Geo.total_append,List.take_append_drop]
  have c := total_le (ys.drop (ys.length-h)) f (fun _ => M)
    (fun x hx => (b x ((List.drop_sublist ..).subset hx)).2)
  rw [total_const,List.length_drop] at c
  have d := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show ys.length-(ys.length-h) ≤ h by omega)) p
  grind

theorem slide_window {ys : List α} {h : Nat} {x y : α} (p : (x,y) ∈ slide ys h)
    (f : α → Rat) (o : ys.Pairwise (fun a b => f a ≤ f b)) :
    f x ≤ f y ∧ ∃ us : List α, us.Sublist ys ∧ us.length = h ∧ ∀ z ∈ us, f x ≤ f z ∧ f z ≤ f y := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp p
  have l : i < ys.length-h := by rwa [slide_length] at hi
  have step (a b : Nat) (ha : a < ys.length) (hb : b < ys.length) (ab : a ≤ b) :
      f ys[a] ≤ f ys[b] := by
    rcases Nat.eq_or_lt_of_le ab with rfl|lt
    · exact Rat.le_refl
    exact List.pairwise_iff_getElem.mp o a b ha hb lt
  unfold slide at e
  erw [List.getElem_zip,List.getElem_take,List.getElem_drop] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨step _ _ _ _ (by omega),(ys.drop i).take h,
    (List.take_sublist ..).trans (List.drop_sublist ..),?_,?_⟩
  · rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
  rw [List.getElem_take,List.getElem_drop]
  rw [List.length_take,List.length_drop] at hj
  exact ⟨step _ _ _ _ (by omega),step _ _ _ _ (by omega)⟩

end EH26.Band
