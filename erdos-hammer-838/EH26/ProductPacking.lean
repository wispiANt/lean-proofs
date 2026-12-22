module

public import EH26.ProductStock

/-! Select exactly a power of two words. Every stage fiber of the
selected list admits simultaneous indices for the completion code. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt EH25.Geo RealPlane

def up (x : Rat) : Nat := x.floor.toNat + 1

theorem round (x : Rat) (hx : 0 ≤ x) : x < (up x : Rat) ∧ (up x : Rat) ≤ x + 1 := by
  have t := one_floor x 1 hx
  rw [Rat.natCast_ofNat,Rat.mul_one] at t
  rw [up,Rat.natCast_add,Rat.natCast_ofNat]
  grind

def width (u : Menu) (p : EH25.Opt.Point) (R ε : Rat) (n j : Nat) :=
  up (R*(u.d.charge (atom n) p j + 4*ε))

private theorem lower_test {R L ε S a : Rat} {n : Nat}
    (pr : 0 < R) (pl : 0 < L) (big : 4 < R*ε)
    (hs : L+4*ε < S) (hn : 0 < n) (ha : -R*ε < a-R*S*norm n) :
    ((up (R*L)+1 : Nat):Rat)*norm n + 1 < a := by
  have e := (round _ (Rat.le_of_lt (Rat.mul_pos pr pl))).2
  have g := Rat.mul_lt_mul_of_pos_left hs pr
  have h := Rat.mul_nonneg (show 0 ≤ R*S - up (R*L)-1 by grind)
    (show 0 ≤ 2*norm n - 1 by have := norm_twice n hn; grind)
  rw [Rat.natCast_add,Rat.natCast_ofNat]
  grind

private theorem upper_test {R ε W a : Rat} {n : Nat}
    (pr : 0 < R) (pe : 0 < ε) (big : 4 < R*ε)
    (hw : 0 ≤ W) (hn : 0 < n) (ha : a-R*W*norm n < R*ε) :
    a + 1 < (up (R*(W+4*ε)):Rat)*norm n := by
  have e := (round _ (Rat.mul_nonneg (Rat.le_of_lt pr) (show 0 ≤ W+4*ε by grind))).1
  have h := Rat.mul_nonneg (show 0 ≤ (up (R*(W+4*ε)):Rat) - R*W by grind)
    (show 0 ≤ 2*norm n - 1 by have := norm_twice n hn; grind)
  grind

noncomputable def fiber (ts : List Word) (rs : List Nat) (f : Observe) (w : Word) : List Word := by
  classical
  exact ts.filter fun v => decide (Agree rs f w v)

theorem fiber_iff {ts : List Word} {rs : List Nat} {f : Observe} {w v : Word} :
    v ∈ fiber ts rs f w ↔ v ∈ ts ∧ Agree rs f w v := by
  classical
  simp [fiber]

structure Packed (u : Menu) (p : EH25.Opt.Point) (c : Nat) (i : Nat → Nat)
    (k m : Nat) (b : Nat → Nat) (ts : List Word) : Prop where
  nd : ts.Nodup
  len : ts.length = 2^m
  words : ts.Sublist (box (alphabet u) (List.range c))
  pos : ∀ w ∈ ts, 0 < prob (List.range c) (data u p i) w
  fits : ∀ w ∈ ts, ∀ j < k, (fiber ts (List.range c) (obs u i j) w).length ≤ 2^(b j)

variable {u : Menu} {p : EH25.Opt.Point} {i : Nat → Nat} {B R ε L : Rat} {k c : Nat}

theorem packing (hu : u.Regular B) (hp : u.Domain p) (st : OrderedStock u p R c i)
    (pk : 0 < k) (pr : 0 < R) (pl : 0 < L) (pe : 0 < ε)
    (big : 4 < R*ε) (room : 2*k*varianceRate u p ≤ R*(ε*ε))
    (size : Eventually fun n => L+4*ε < (u.d.sample (atom n) p).S) :
    Eventually fun n => ∃ ts, Packed u p c i k (up (R*L)) (width u p R ε n) ts := by
  let as := alphabet u
  let rs := List.range c
  let q := data u p i
  let f := obs u i
  let h : Distribution as rs q := distrib hp st.mem
  let nd : rs.Nodup := List.nodup_range
  have e := h.uniform nd f k
  have late : Eventually (fun n => 0 < n) := ⟨1,fun _ m => m⟩
  apply ((e.and size).and late).mono
  rintro n ⟨⟨acc,sz⟩,hn⟩
  let fs := fun j => info as q (f j) n
  have space : 2*k*total rs (magnitude as q) ≤ R*ε*(R*ε) := by
    have a := Rat.mul_le_mul_of_nonneg_left room (Rat.le_of_lt pr)
    change 2*k*total (List.range c) (magnitude (alphabet u) (data u p i)) ≤ _
    rw [st.rate]
    grind
  obtain ⟨ys,sub,g,mass⟩ := typical nd h.nonneg h.normal fs _ (fun j => h.second (f j) n) k _
    (Rat.mul_pos pr pe) space
  have dev (w : Word) (hw : w ∈ ys) (j : Nat) (hj : j < k) :
      -R*ε < read rs (fs j) w - R*u.d.charge (atom n) p j * norm n ∧
        read rs (fs j) w - R*u.d.charge (atom n) p j * norm n < R*ε := by
    have t := (g w hw).2 j hj
    unfold Deviation at t
    rw [← st.expected_total hu hp j hn]
    change -R*ε < read rs (fs j) w - total rs (fun r => weighted as (q r) (fs j r)) ∧
      read rs (fs j) w - total rs (fun r => weighted as (q r) (fs j r)) < R*ε
    grind
  have m : 2^up (R*L) ≤ ys.length := by
    apply many mass
    intro w hw
    have t := acc w (sub.subset hw) _ (List.mem_range.mpr pk) (g w hw).1
    have a := t.small _ (lower_test pr pl big sz hn (dev w hw _ pk).1)
    rw [show f 0 = fun _ _ => none from rfl,h.unit] at a
    exact a
  let ts := ys.take (2^up (R*L))
  have s : ts.Sublist ys := List.take_sublist _ _
  have sb := s.trans sub
  have pos := fun w (hw : w ∈ ts) => (g w (s.subset hw)).1
  refine ⟨ts,List.Pairwise.sublist sb (tables_nodup _ _ _ nd (fun _ => hu.letters)),
    by rw [show ts = _ from rfl,List.length_take,Nat.min_eq_left m],sb,pos,?_⟩
  intro w hw j hj
  apply fiber_bound h nd ((tables_iff _ _ _ nd w).mp (sb.subset hw)).1 (pos w hw)
    (List.filter_sublist.trans sb) (fun v hv => (fiber_iff.mp hv).2)
  intro v hv
  have hv' := (fiber_iff.mp hv).1
  have t := acc v (sb.subset hv') _ (List.mem_range.mpr hj) (pos v hv')
  exact t.large _ (upper_test pr pe big (charge_pos hu hp hn j) hn (dev v (s.subset hv') j hj).2)

end EH26.Geo.Words
