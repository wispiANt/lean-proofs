module

public import Green24.ConePrice

@[expose] public section

namespace Green24.Cone

structure Bi (Q : Ray → Ray → Int) : Prop where
  first : ∀ q, Linear fun p => Q p q
  second : ∀ p, Linear fun q => Q p q

theorem Bi.upper {Q : Ray → Ray → Int} (h : Bi Q) : Upper Q :=
  ⟨fun q => (h.first q).regular, fun p => (h.second p).regular⟩

theorem Bi.plus {Q R : Ray → Ray → Int} (a : Bi Q) (b : Bi R) :
    Bi (fun p q => Q p q + R p q) :=
  ⟨fun q => (a.first q).plus (b.first q),fun p => (a.second p).plus (b.second p)⟩

theorem Bi.diff {Q R : Ray → Ray → Int} (a : Bi Q) (b : Bi R) :
    Bi (fun p q => Q p q - R p q) :=
  ⟨fun q => (a.first q).diff (b.first q),fun p => (a.second p).diff (b.second p)⟩

theorem Bi.multiple {Q : Ray → Ray → Int} (a : Bi Q) (k : Int) :
    Bi (fun p q => k*Q p q) :=
  ⟨fun q => (a.first q).multiple k,fun p => (a.second p).multiple k⟩

def sym (f g : Ray → Int) (p q : Ray) := f p*g q + f q*g p

theorem Bi.symm {f g : Ray → Int} (a : Linear f) (b : Linear g) : Bi (sym f g) := by
  unfold sym
  constructor <;> intro r <;> constructor
  all_goals first
    | intro p q; rw [a.sum,b.sum]; grind
    | intro k p h; rw [a.hom _ _ h,b.hom _ _ h]; grind

def base (f : Ray → Int) (p q : Ray) := sym f Ray.u p q-p.u*q.u

theorem Bi.base {f : Ray → Int} (a : Linear f) : Bi (Cone.base f) := by
  apply (Bi.symm a Linear.u).diff
  constructor <;> intro p <;> constructor <;> intros <;> simp only [add,scale] <;> grind

def cost (both : Bool) (p q : Ray) :=
  800*base Ray.c p q +
    sym Ray.b (fun r => tariff both r.c r.d r.a r.x r.y r.u) p q +
    sym Ray.f (fun r => tariff both r.c r.d r.x r.y r.a r.u) p q +
    sym Ray.g (fun r => tariff both r.c r.d r.y r.a r.x r.u) p q

theorem Linear.tariff (both : Bool) {a x y : Ray → Int}
    (ha : Linear a) (hx : Linear x) (hy : Linear y) :
    Linear fun r => Green24.tariff both r.c r.d (a r) (x r) (y r) r.u := by
  cases both
  · exact (((Linear.c.multiple 794).diff (Linear.d.multiple 600)).diff
      (ha.multiple 1200)).plus (Linear.u.multiple 800)
  · exact ((((Linear.c.multiple 394).diff (Linear.d.multiple 300)).diff
      (ha.multiple 600)).plus ((hx.diff hy).multiple 150)).plus (Linear.u.multiple 800)

theorem Bi.cost (both : Bool) : Bi (Cone.cost both) :=
  ((((Bi.base Linear.c).multiple 800).plus
    (Bi.symm Linear.b (Linear.tariff both Linear.a Linear.x Linear.y))).plus
    (Bi.symm Linear.f (Linear.tariff both Linear.x Linear.y Linear.a))).plus
    (Bi.symm Linear.g (Linear.tariff both Linear.y Linear.a Linear.x))

inductive Strategy where
  | excluded
  | joint
  | weighted (n : Fin 16) (i j k : Source)
deriving Repr, DecidableEq

def value (both : Bool) (s : Strategy) (p q : Ray) : Int :=
  match s with
  | .excluded => 225*sumG p q + (sym Ray.c Ray.d p q-300*base Ray.m p q)
  | .joint => 600*sumG p q + (-1)*cost both p q
  | .weighted r i j k =>
    let n : Int := r.val
    2400*sumW n i j k p q +
      ((16-n)*16)*(((32-n)*800)*base Ray.c p q - 32*cost both p q)

theorem upper_value (both : Bool) (s : Strategy) : Upper (value both s) := by
  cases s with
  | excluded =>
    exact (sumG_upper.times (by decide : (0:Int) ≤ 225)).plus
      (((Bi.symm Linear.c Linear.d).diff ((Bi.base Linear.m).multiple 300)).upper)
  | joint =>
    exact (sumG_upper.times (by decide : (0:Int) ≤ 600)).plus
      (((Bi.cost both).multiple (-1)).upper)
  | weighted r i j k =>
    let n : Int := r.val
    have h := sumW_upper (show 0 ≤ n by unfold n; omega) (show n < 16 by unfold n; omega) i j k
    exact (h.times (by decide : (0:Int) ≤ 2400)).plus
      (((((Bi.base Linear.c).multiple ((32-n)*800)).diff ((Bi.cost both).multiple 32)).multiple
        ((16-n)*16)).upper)

theorem cost_diag (both : Bool) (a x y : Cell) (u : Nat) :
    let p := rowRay a x y u
    let c := a.c+x.c+y.c
    let d := a.d+x.d+y.d
    cost both p p = 2*(rawCharge (c+d) c d (a.c*a.d+x.c*x.d+y.c*y.d)
      (x.c*a.d+y.c*x.d+a.c*y.d) (y.c*a.d+a.c*x.d+x.c*y.d) u both - 1800) := by
  cases both <;> simp only [cost,base,sym,tariff,rawCharge,rowRay,Ray.c,Ray.d,
    if_true,if_false,Bool.false_eq_true,Int.natCast_add,Int.natCast_mul] <;> grind

theorem base_diag (a x y : Cell) (u : Nat) :
    let p := rowRay a x y u
    400*base Ray.c p p = floorCost (a.c+x.c+y.c) u := by
  simp only [base,sym,Ray.c,rowRay,floorCost,Int.natCast_add]
  grind

def leaf (both : Bool) (s : Strategy) (rays : List Ray) :=
  rays.all fun p => rays.all fun q => decide (value both s p q ≤ 0)

theorem leaf_sound {both : Bool} {s : Strategy} {rays : List Ray}
    (ok : leaf both s rays = true) {p : Ray} (hp : Span rays p) :
    value both s p p ≤ 0 := by
  apply (upper_value both s).hull _ hp
  intro x hx y hy
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok x hx) y hy)

end Green24.Cone
