module

public import LowGridPack

@[expose] public section

namespace AllColours.Bounded.Grid.Pack
set_option maxHeartbeats 800000

def lim : ℕ := 2^96

/-- A column stores the prefix cost and mass before a terminal index,
and the same quantities including its upper mass. -/
structure Col where
  d : ℕ
  e : ℕ
  y : ℕ
  z : ℕ
  t : ℕ
  u : ℕ

def Col.prepend (c s : Col) : Col :=
  ⟨base*s.d+c.d,base*s.e+c.e,base*s.y+c.y,base*s.z+c.z,base*s.t+c.t,base*s.u+c.u⟩

def Col.small (c : Col) := decide (c.d ≤ lim^2 ∧ c.e ≤ lim^2 ∧ c.y ≤ lim ∧
  c.z ≤ lim ∧ c.t ≤ lim ∧ c.u = 1)

structure Coeff where
  r : ℕ
  u : ℕ
  x : ℕ
  a : ℕ

def Coeff.small (p : Coeff) := decide (p.r ≤ lim ∧ p.u ≤ lim^2 ∧ p.x ≤ lim ∧ p.a ≤ lim^2)

def Coeff.run (p : Coeff) (d y t u : ℕ) :=
  test (d+p.a*u) (p.r*y+p.u*u+p.x*t) (bias*u)

def Coeff.check (p : Coeff) (s : Col) := p.run s.d s.y s.t s.u && p.run s.e s.z s.t s.u
def Coeff.holds (p : Coeff) (c : Col) :=
  c.d+p.a ≤ p.r*c.y+p.u+p.x*c.t ∧ c.e+p.a ≤ p.r*c.z+p.u+p.x*c.t

variable {p : Coeff} {s c : Col}

lemma single {d y t D Y T U : ℕ} (hp : p.small) (hd : d ≤ lim^2)
    (hy : y ≤ lim) (ht : t ≤ lim)
    (ok : p.run (base*D+d) (base*Y+y) (base*T+t) (base*U+1)) :
    d + p.a ≤ p.r*y+p.u+p.x*t ∧ p.run D Y T U := by
  simp only [Coeff.small,decide_eq_true_eq] at hp
  have ha : d+p.a < bias :=
    (Nat.add_le_add hd hp.2.2.2).trans_lt (by decide)
  have hb : p.r*y+p.u+p.x*t < bias :=
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hp.1 hy) hp.2.1)
      (Nat.mul_le_mul hp.2.2.1 ht)).trans_lt (by decide)
  rw [Coeff.run,show base*D+d+p.a*(base*U+1) = base*(D+p.a*U)+(d+p.a) by ring,
    show p.r*(base*Y+y)+p.u*(base*U+1)+p.x*(base*T+t) =
      base*(p.r*Y+p.u*U+p.x*T)+(p.r*y+p.u+p.x*t) by ring,
    show bias*(base*U+1) = base*(bias*U)+bias by ring] at ok
  exact peel ha hb ok

lemma split (hp : p.small) (hc : c.small) (ok : p.check (c.prepend s)) :
    p.holds c ∧ p.check s := by
  simp only [Col.small,decide_eq_true_eq] at hc
  obtain ⟨d,e,y,z,t,u⟩ := hc
  simp only [Coeff.check,Col.prepend,u,Bool.and_eq_true] at ok ⊢
  have l := single hp d y t ok.1
  have r := single hp e z t ok.2
  exact ⟨⟨l.1,r.1⟩,l.2,r.2⟩

end AllColours.Bounded.Grid.Pack
