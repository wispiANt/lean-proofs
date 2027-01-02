module

public import Green24.Facet

@[expose] public section

namespace Green24.Cone

inductive Source where
  | split | separate | joint
deriving Repr, DecidableEq

def quoteSlot (x a b : Ray → Int) (n : Int) (mode : Source) (p q : Ray) :=
  let r := (16-n)*4
  let out := polarized x b Ray.u p q
  match mode with
  | .split => facet x b n p q
  | .separate => r*(32*out+n*polarized x a Ray.u p q)
  | .joint => r*((32-n)*out+n*polarized x (fun r => a r+b r) Ray.u p q)

theorem quote_upper {x a b : Ray → Int} (hx : Linear x) (ha : Linear a) (hb : Linear b)
    {n : Int} (lo : 0 ≤ n) (hi : n < 16) (mode : Source) : Upper (quoteSlot x a b n mode) := by
  have r : 0 ≤ (16-n)*4 := by omega
  have z := polarized_upper hx hb Linear.u
  cases mode
  · exact facet_upper hx hb (by omega)
  · exact ((z.times (by decide : (0:Int) ≤ 32)).plus
      ((polarized_upper hx ha Linear.u).times lo)).times r
  · exact ((z.times (show 0 ≤ 32-n by omega)).plus
      ((polarized_upper hx (ha.plus hb) Linear.u).times lo)).times r

theorem quote_diag {x a b : Ray → Int} {p : Ray} {X A B U : Nat} (hx : x p=X)
    (ha : a p=A) (hb : b p=B) (hu : p.u=U) (n : Int) (mode : Source) :
    slotPrice X A B U n ≤ quoteSlot x a b n mode p p := by
  have i := polarized_diag x a Ray.u p hx ha hu
  have o := polarized_diag x b Ray.u p hx hb hu
  have j := polarized_diag x (fun t => a t+b t) Ray.u p hx
    (show a p+b p=↑(A+B) by omega) hu
  have f := facet_diag x b p (by omega) (by omega) (by omega) n
  rw [hx,hb,hu] at f
  cases mode <;> simp only [quoteSlot,slotPrice,i,o,j,f] <;> omega

def Ray.c (p : Ray) := p.a+p.x+p.y
def Ray.d (p : Ray) := p.b+p.f+p.g
def Ray.m (p : Ray) := p.c+p.d

def sumG (p q : Ray) :=
  polarized Ray.x (fun r => r.a+r.b) Ray.u p q +
  polarized Ray.y (fun r => r.x+r.f) Ray.u p q +
  polarized Ray.a (fun r => r.y+r.g) Ray.u p q

def sumW (n : Int) (i j k : Source) (p q : Ray) :=
  quoteSlot Ray.x Ray.a Ray.b n i p q +
  quoteSlot Ray.y Ray.x Ray.f n j p q +
  quoteSlot Ray.a Ray.y Ray.g n k p q

theorem Linear.x : Linear Ray.x := by constructor <;> intros <;> rfl
theorem Linear.a : Linear Ray.a := by constructor <;> intros <;> rfl
theorem Linear.y : Linear Ray.y := by constructor <;> intros <;> rfl
theorem Linear.b : Linear Ray.b := by constructor <;> intros <;> rfl
theorem Linear.f : Linear Ray.f := by constructor <;> intros <;> rfl
theorem Linear.g : Linear Ray.g := by constructor <;> intros <;> rfl
theorem Linear.c : Linear Ray.c := (Linear.a.plus Linear.x).plus Linear.y
theorem Linear.d : Linear Ray.d := (Linear.b.plus Linear.f).plus Linear.g
theorem Linear.m : Linear Ray.m := Linear.c.plus Linear.d

theorem sumG_upper : Upper sumG :=
  ((polarized_upper Linear.x (Linear.a.plus Linear.b) Linear.u).plus
    (polarized_upper Linear.y (Linear.x.plus Linear.f) Linear.u)).plus
      (polarized_upper Linear.a (Linear.y.plus Linear.g) Linear.u)

theorem sumW_upper {n : Int} (lo : 0 ≤ n) (hi : n < 16) (i j k : Source) :
    Upper (sumW n i j k) :=
  ((quote_upper Linear.x Linear.a Linear.b lo hi i).plus
    (quote_upper Linear.y Linear.x Linear.f lo hi j)).plus
      (quote_upper Linear.a Linear.y Linear.g lo hi k)

def rowRay (a x y : Cell) (u : Nat) : Ray := ⟨a.c,x.c,y.c,a.d,x.d,y.d,u⟩

theorem sumG_diag (a x y : Cell) (u : Nat) :
    let p := rowRay a x y u
    sumG p p = (G4 x.c a.mass u:Int)+G4 y.c x.mass u+G4 a.c y.mass u := by
  intro p
  unfold sumG
  rw [polarized_diag _ _ _ p (show p.x=x.c by rfl) (show p.a+p.b=↑a.mass by simp [p,rowRay,Cell.mass])
      (show p.u=u by rfl),
    polarized_diag _ _ _ p (show p.y=y.c by rfl) (show p.x+p.f=↑x.mass by simp [p,rowRay,Cell.mass])
      (show p.u=u by rfl),
    polarized_diag _ _ _ p (show p.a=a.c by rfl) (show p.y+p.g=↑y.mass by simp [p,rowRay,Cell.mass])
      (show p.u=u by rfl)]

theorem sumW_diag (a x y : Cell) (u : Nat) (n : Int) (i j k : Source) :
    let p := rowRay a x y u
    slotPrice x.c a.c a.d u n + slotPrice y.c x.c x.d u n + slotPrice a.c y.c y.d u n ≤
      sumW n i j k p p := by
  intro p
  exact Int.add_le_add (Int.add_le_add (quote_diag rfl rfl rfl rfl _ _)
    (quote_diag rfl rfl rfl rfl _ _)) (quote_diag rfl rfl rfl rfl _ _)

end Green24.Cone
