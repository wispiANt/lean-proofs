module

public import Green24.Margins

@[expose] public section

namespace Green24.Cone

/-- The coordinates are the three majority rows, three minority rows
and the majority width. We clear common denominators on every ray. -/
structure Ray where
  a : Int
  x : Int
  y : Int
  b : Int
  f : Int
  g : Int
  u : Int
deriving Repr, DecidableEq

def add (p q : Ray) : Ray :=
  ⟨p.a+q.a,p.x+q.x,p.y+q.y,p.b+q.b,p.f+q.f,p.g+q.g,p.u+q.u⟩
def scale (k : Int) (p : Ray) : Ray :=
  ⟨k*p.a,k*p.x,k*p.y,k*p.b,k*p.f,k*p.g,k*p.u⟩

/-- Positive rational conic hull, represented without division. -/
inductive Span (s : List Ray) : Ray → Prop
  | zero : Span s ⟨0,0,0,0,0,0,0⟩
  | ray {p} : p ∈ s → Span s p
  | plus {p q} : Span s p → Span s q → Span s (add p q)
  | mul {p : Ray} {k : Int} : 0 ≤ k → Span s p → Span s (scale k p)
  | cancel {p : Ray} {k : Int} : 0 < k → Span s (scale k p) → Span s p

structure Regular (F : Ray → Int) : Prop where
  sub : ∀ p q, F (add p q) ≤ F p + F q
  hom : ∀ k p, 0 ≤ k → F (scale k p) = k*F p

structure Linear (f : Ray → Int) : Prop where
  sum : ∀ p q, f (add p q) = f p + f q
  hom : ∀ k p, 0 ≤ k → f (scale k p) = k*f p

theorem Linear.regular {f : Ray → Int} (h : Linear f) : Regular f :=
  ⟨fun p q => Int.le_of_eq (h.sum p q),h.hom⟩

theorem Regular.plus {f g : Ray → Int} (a : Regular f) (b : Regular g) :
    Regular fun p => f p + g p := by
  constructor
  · intro p q
    have := a.sub p q
    have := b.sub p q
    omega
  · intro k p h
    rw [a.hom k p h,b.hom k p h,Int.mul_add]

theorem Regular.maxima {f g : Ray → Int} (a : Regular f) (b : Regular g) :
    Regular fun p => max (f p) (g p) := by
  constructor
  · intro p q
    have := a.sub p q
    have := b.sub p q
    omega
  · intro k p h
    rw [a.hom k p h,b.hom k p h]
    rcases Int.le_total (f p) (g p) with e|e
    · have := Int.mul_le_mul_of_nonneg_left e h
      rw [show max (f p) (g p)=g p by omega]; omega
    · have := Int.mul_le_mul_of_nonneg_left e h
      rw [show max (f p) (g p)=f p by omega]; omega

theorem Regular.times {f : Ray → Int} {k : Int} (a : Regular f) (h : 0 ≤ k) :
    Regular fun p => k*f p := by
  constructor
  · intro p q
    rw [← Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left (a.sub p q) h
  · intro t p ht
    rw [a.hom t p ht,Int.mul_left_comm]

theorem Regular.hull {f : Ray → Int} (a : Regular f) {s : List Ray}
    (le : ∀ p ∈ s, f p ≤ 0) {q : Ray} (hq : Span s q) : f q ≤ 0 := by
  induction hq with
  | zero =>
    let z : Ray := ⟨0,0,0,0,0,0,0⟩
    have e := a.hom 0 z (by decide)
    change f z = 0*f z at e
    exact Int.le_of_eq (e.trans (Int.zero_mul _))
  | ray hp => exact le _ hp
  | @plus p q _ _ _ _ => have := a.sub p q; omega
  | @mul p k hk _ ih =>
    rw [a.hom k p hk]
    have := Int.mul_le_mul_of_nonneg_left ih hk
    omega
  | @cancel p k hk _ ih =>
    rw [a.hom k p (by omega)] at ih
    apply Int.le_of_mul_le_mul_left _ hk
    omega

structure Upper (Q : Ray → Ray → Int) : Prop where
  first : ∀ q, Regular fun p => Q p q
  second : ∀ p, Regular fun q => Q p q

theorem Upper.hull {Q : Ray → Ray → Int} (a : Upper Q) {s : List Ray}
    (le : ∀ p ∈ s, ∀ q ∈ s, Q p q ≤ 0) {r : Ray} (hr : Span s r) : Q r r ≤ 0 :=
  (a.first r).hull (fun p hp => (a.second p).hull (le p hp) hr) hr

theorem Upper.plus {Q R : Ray → Ray → Int} (a : Upper Q) (b : Upper R) :
    Upper (fun p q => Q p q + R p q) :=
  ⟨fun q => (a.first q).plus (b.first q),fun p => (a.second p).plus (b.second p)⟩

theorem Upper.maxima {Q R : Ray → Ray → Int} (a : Upper Q) (b : Upper R) :
    Upper (fun p q => max (Q p q) (R p q)) :=
  ⟨fun q => (a.first q).maxima (b.first q),fun p => (a.second p).maxima (b.second p)⟩

theorem Upper.times {Q : Ray → Ray → Int} (a : Upper Q) {k : Int} (h : 0 ≤ k) :
    Upper (fun p q => k*Q p q) :=
  ⟨fun q => (a.first q).times h,fun p => (a.second p).times h⟩

def clipped (f : Ray → Int) (p q : Ray) := max 0 (f p) * max 0 (f q)

theorem Upper.clipped {f : Ray → Int} (a : Linear f) : Upper (Cone.clipped f) := by
  have z : Regular fun _ => 0 := by constructor <;> intros <;> simp
  have h := z.maxima a.regular
  constructor
  · intro q
    unfold Cone.clipped
    simp only [Int.mul_comm _ (max 0 (f q))]
    exact h.times (by omega)
  · intro p
    exact h.times (by omega)

end Green24.Cone
