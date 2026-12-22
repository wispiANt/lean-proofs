module

public import EH26.ProductRun

/-! Header and stage rounding overheads. At scale R the aggregate
extra cost is bounded by R² ε (10 B + 1), including the first words. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt Erdos838.Geometry EH25.Geo

private theorem longest_le {R B E : Rat} (pr : 0 < R) (pb : 0 ≤ B) (pe : 0 ≤ E)
    {W V : Nat → Rat} (cost : ∀ j, V j ≤ R*W j + E)
    {es : List (List Nat)} (bd : ∀ e ∈ es, (e.length:Rat) ≤ B) :
    longest V es ≤ R*longest W es + B*E := by
  have mx (a b : Rat) : max a b = if a ≤ b then b else a := rfl
  induction es with
  | nil =>
    have := Rat.mul_nonneg pb pe
    rw [longest,longest]
    grind
  | cons e es ih =>
    specialize ih (fun x hx => bd x (List.mem_cons_of_mem _ hx))
    have x := total_le e V (fun j => R*W j + E) (fun j _ => cost j)
    rw [total_add,total_mul,total_const] at x
    have y := Rat.mul_le_mul_of_nonneg_right (bd e List.mem_cons_self) pe
    have z := Rat.mul_le_mul_of_nonneg_left (in_longest (ls:=e::es) W
      List.mem_cons_self) (Rat.le_of_lt pr)
    have a : longest W es ≤ longest W (e::es) := by rw [longest,mx]; split <;> grind
    have t := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt pr)
    rw [longest,mx]
    split <;> grind

theorem cast_sum (f : Nat → Nat) (c : Nat) :
    (subtotal f c : Rat) = total (List.range c) (fun j => (f j:Rat)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [subtotal,Rat.natCast_add,ih,List.range_succ,total_append,total,total,Rat.add_zero]

variable {u : Family} {p : EH25.Opt.Point} {B R ε L U : Rat} {i : Nat → Nat} {c n : Nat}

private theorem load_le (hu : u.menu.Regular B) (hp : u.menu.Domain p)
    (st : OrderedStock u.menu p R c i) (pr : 0 < R) (pe : 0 < ε)
    (big : (u.k:Rat)+1 ≤ R*ε) (hn : 0 < n)
    (d : Dir) (r : Nat) (hr : r ∈ List.range c) :
    (load u i (width u.menu p R ε n) d r : Rat) ≤
      R*longest (u.menu.d.charge (atom n) p) ((u.entry (i r)).runs (flag d)) + B*(5*R*ε) := by
  let w := fun j => ((u.k + width u.menu p R ε n j : Nat):Rat)
  have h : ∀ j, w j ≤ R*u.menu.d.charge (atom n) p j + 5*R*ε := by
    intro j
    have nn := charge_pos hu hp hn j
    have t := (round (R*(u.menu.d.charge (atom n) p j + 4*ε))
      (Rat.mul_nonneg (Rat.le_of_lt pr) (by grind))).2
    unfold w width
    rw [Rat.natCast_add]
    grind
  have a := hu.lengths _ (st.mem r hr)
  have e : ∀ e ∈ (u.entry (i r)).runs (flag d), (e.length:Rat) ≤ B := by
    cases d
    · exact a.1
    · exact a.2
  have z : 0 ≤ B := by have := hu.pos; grind
  have t := longest_le pr z (show 0 ≤ 5*R*ε by have := Rat.mul_pos pr pe; grind) h e
  have b := longest_nonneg w ((u.entry (i r)).runs (flag d))
  have l := (one_floor _ 1 b).1
  rw [Rat.natCast_ofNat,Rat.mul_one] at l
  exact Rat.le_trans l t

theorem all_loads (hu : u.menu.Regular B) (hp : u.menu.Domain p)
    (st : OrderedStock u.menu p R c i) (pr : 0 < R) (pe : 0 < ε)
    (big : (u.k:Rat)+1 ≤ R*ε) (hn : 0 < n) :
    let b := width u.menu p R ε n
    ((subtotal (load u i b .cup) c + subtotal (load u i b .cap) c : Nat):Rat) ≤
      R*R*((u.menu.d.sample (atom n) p).N + 10*B*ε) := by
  intro b
  let F := fun a => (u.menu.d.chains a).cost (u.menu.d.charge (atom n) p)
  rw [Rat.natCast_add,cast_sum,cast_sum,← total_add]
  apply Rat.le_trans (b:=total (List.range c) (fun r => R*F (i r) + 10*B*R*ε))
  · apply total_le
    intro r hr
    have x := load_le hu hp st pr pe big hn .cup r hr
    have y := load_le hu hp st pr pe big hn .cap r hr
    change _ ≤ R*(longest _ ((u.entry (i r)).runs (flag .cup)) +
      longest _ ((u.entry (i r)).runs (flag .cap))) + 10*B*R*ε
    unfold b
    grind
  · rw [total_add,total_mul,st.sum F,total_const,List.length_range]
    have x := Rat.mul_le_mul_of_nonneg_right (st.length hp pr)
      (show 0 ≤ 10*B*R*ε by
        have := Rat.mul_nonneg (show 0 ≤ B by have := hu.pos; grind)
          (Rat.le_of_lt (Rat.mul_pos pr pe))
        grind)
    change _ ≤ R*R*(weighted u.menu.d.entries p.w F + 10*B*ε)
    grind

theorem budget (hu : u.menu.Regular B) (hp : u.menu.Domain p)
    (st : OrderedStock u.menu p R c i) (pr : 1 ≤ R) (pe : 0 < ε) (pl : 0 < L)
    (big : (u.k:Rat)+1 ≤ R*ε) (room : 2*L+4 ≤ R*ε) (hn : 0 < n)
    (good : (u.menu.d.sample (atom n) p).N < U-(10*B+1)*ε) :
    let b := width u.menu p R ε n
    ((2*(up (R*L)+1) + subtotal (load u i b .cup) c +
      subtotal (load u i b .cap) c : Nat):Rat) ≤ R^2*U := by
  have pR : 0 < R := by grind
  have a := all_loads hu hp st pR pe big hn
  have b := Rat.mul_lt_mul_of_pos_left good (Rat.mul_pos pR pR)
  have t := (round _ (Rat.le_of_lt (Rat.mul_pos pR pl))).2
  have z := Rat.mul_le_mul_of_nonneg_left room (Rat.le_of_lt pR)
  intro b'
  rw [Nat.add_assoc,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,
    Rat.natCast_ofNat,Rat.pow_succ,Rat.pow_one]
  unfold b'
  grind

end EH26.Geo.Words
