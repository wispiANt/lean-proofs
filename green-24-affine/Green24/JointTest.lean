module

public import Green24.Fast

@[expose] public section

namespace Green24

def rowMain (a b c : Cell) (paid : Bool) (x y : Nat) :=
  let w := Cell.mk x y 0
  let q := partScore a b c x y
  if paid then smaller q (outerSlot a b w + outerSlot b c w + outerSlot c a w +
    allowance (a.c+b.c+c.c) (x+y)) else q

def best (a b c : Cell) (m : Nat) (paid : Bool) :=
  peak (m-2) fun u =>
    (peak u fun x => rowMain a b c paid x (u-x)) +
    (if u=0 then peak (m-3) fun v => tailScore a b c m u (v+1)
     else peak (m-2-u) fun v => tailScore a b c m u v)

def boundMain (a b c w : Cell) (paid : Bool) :=
  rowMain a b c paid w.x w.y + kernel a.d b.mass w.d + kernel b.d c.mass w.d + kernel c.d a.mass w.d

theorem best_ok {a b c w : Cell} {m z x k : Nat} {paid : Bool}
    (ct : Critical m z w.mass x) (cap : x ≤ z)
    (bnd : x ≤ boundMain a b c w paid + k) :
    x + H (m-w.mass) ≤ best a b c m paid + k := by
  have l : 2 ≤ m-w.mass := by
    have p := ct.2.1
    by_cases a : m-w.mass ≤ 1
    · rw [hsmall a] at p; omega
    omega
  have p := ct.1
  have e : w.x+w.y+w.d = w.mass := rfl
  have q := peak_ok (f := fun i => rowMain a b c paid i (w.c-i)) (show w.x ≤ w.c by unfold Cell.c; omega)
  rw [show w.c-w.x=w.y by unfold Cell.c; omega] at q
  have s : w.c+w.d=w.mass := rfl
  have t : tailScore a b c m w.c w.d ≤
      (if w.c=0 then peak (m-3) fun v => tailScore a b c m w.c (v+1)
       else peak (m-2-w.c) fun v => tailScore a b c m w.c v) := by
    split
    · have h := peak_ok (f := fun z => tailScore a b c m w.c (z+1)) (show w.d-1 ≤ m-3 by omega)
      rw [show w.d-1+1=w.d by omega] at h
      exact h
    · exact peak_ok (by omega)
  have h : rowMain a b c paid w.x w.y + tailScore a b c m w.c w.d ≤ best a b c m paid := by
    apply Nat.le_trans (Nat.add_le_add q t)
    apply Nat.le_trans _ (peak_ok (show w.c ≤ m-2 by omega))
    exact Nat.le_refl _
  unfold tailScore at h
  rw [s] at h
  unfold boundMain at bnd
  omega

theorem option_left (h : Profile) (w : Cell) :
    h.direct 1 w ≤ boundMain h.a h.c h.b w false ∧
    h.adjusted 1 w ≤ boundMain h.a h.c h.b w true := by
  have s : h.a.c+h.c.c+h.b.c=h.sum.c := by simp only [Profile.sum,Cell.c]; omega
  simp only [boundMain,rowMain,if_true,Bool.false_eq_true,if_false,partScore,smaller_eq,
    Profile.adjusted,Profile.direct,Profile.cycle,outer_eq,minorCap,s]
  have same (i j : Cell) :
      joint i j w = primary i j ⟨w.x,w.y,0⟩+kernel i.d j.mass w.d := rfl
  have cro (i j : Cell) : outerSlot i j w = outerSlot i j ⟨w.x,w.y,0⟩ := rfl
  simp only [same,cro,Cell.c]
  omega

theorem option_right (h : Profile) (w : Cell) :
    h.direct 2 w ≤ boundMain h.a h.b h.c w false ∧
    h.adjusted 2 w ≤ boundMain h.a h.b h.c w true := by
  have s : h.a.c+h.b.c+h.c.c=h.sum.c := by simp only [Profile.sum,Cell.c]; omega
  simp only [boundMain,rowMain,if_true,Bool.false_eq_true,if_false,partScore,smaller_eq,
    Profile.adjusted,Profile.direct,Profile.cycle,Int.reduceEq,outer_eq,minorCap,s]
  have same (i j : Cell) :
      joint i j w = primary i j ⟨w.x,w.y,0⟩+kernel i.d j.mass w.d := rfl
  have cro (i j : Cell) : outerSlot i j w = outerSlot i j ⟨w.x,w.y,0⟩ := rfl
  simp only [same,cro,Cell.c]
  omega

def overall (m : Nat) (h : Profile) (paid : Bool) :=
  pairPeak m (best h.a h.c h.b m paid) (best h.a h.b h.c m paid)

def testBoth (m : Nat) (h : Profile) :=
  decide (min (min (K m) h.inner) h.sameCap + overall m h false ≤ m*m) ||
  decide (h.paidCap + overall m h true ≤ m*m)

theorem Data.testBoth_ok {B U V : List Int} {P : List Copy}
    (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (cp : 0 < (major p B).length) (dp : 0 < (minor p B).length)
    (crit : Critical B.length (Total B) U.length (cnt P 1) ∨ Critical B.length (Total B) V.length (cnt P 2))
    (ok : testBoth B.length (profile p B) = true) :
    Budget B.length U.length V.length P.length := by
  obtain ⟨x,a⟩ := D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)
  obtain ⟨y,b⟩ := D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)
  have em {x w : Nat} (h : x ≤ Match B * w) : x ≤ 0 ∨ 0 < w := by
    cases w with
    | zero => simp at h; omega
    | succ w => omega
  have L := D.options p (.inl rfl) (W := U) (fun _ => D.first)
  have R := D.options p (.inr rfl) (W := V) (fun _ => D.second)
  let h := profile p B
  let u := cell p (negs U)
  let v := cell p (negs V)
  have lu : u.mass = U.length := by simp [u,negs]
  have lv : v.mass = V.length := by simp [v,negs]
  have l := option_left h u
  have r := option_right h v
  have aux (paid : Bool) (i j : Nat)
      (a' : cnt P 1 ≤ boundMain h.a h.c h.b u paid+i)
      (b' : cnt P 2 ≤ boundMain h.a h.b h.c v paid+j) :
      cnt P 1 + H (B.length-U.length) + (cnt P 2 + H (B.length-V.length)) ≤
        overall B.length h paid + i+j := by
    have q := pair_ok (a := best h.a h.c h.b B.length paid+i)
      (b := best h.a h.b h.c B.length paid+j) (total_le B) crit (em a) (em b)
      (fun k => by rw [← lu] at k ⊢; exact best_ok k x a')
      (fun k => by rw [← lv] at k ⊢; exact best_ok k y b')
    unfold overall pairPeak at *
    omega
  obtain ⟨d,e⟩ := D.costs st p cp dp
  have s : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  unfold Budget
  rcases (Bool.or_eq_true _ _).mp ok with q|q
  · have z := aux false 0 0 (Nat.le_trans L.1 l.1) (Nat.le_trans R.1 r.1)
    have := D.internal st
    have := (D.profile_caps p).1
    have := of_decide_eq_true q
    unfold h at z
    omega
  · have z := aux true (penalty P p 1 B U) (penalty P p 2 B V)
      (Nat.le_trans L.2 (Nat.add_le_add l.2 (Nat.le_refl _)))
      (Nat.le_trans R.2 (Nat.add_le_add r.2 (Nat.le_refl _)))
    have := of_decide_eq_true q
    unfold h at z
    omega

end Green24
