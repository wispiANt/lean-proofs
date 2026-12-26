module

public import CancellativeFive.Light
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Int.Basic

@[expose] public section

/-! Midpoint compatibility for the dyadic replay in `Light`.

A point lies on a table segment `s` when its `b` and `c` coordinates are the
exact linear interpolation of the segment endpoints, cross-multiplied in `ℤ`.
If every coordinate of a box is divisible by `2^(k+1)`, then `Light.mid` is
the exact midpoint, it lies on the same segment and both halves have all
coordinates divisible by `2^k`. Floor division therefore never rounds during
the 24 levels of `verify`, because the knots carry the factor `2^24`. -/
namespace CancellativeFive.Light

/-- `p` lies on the closed segment `s` and its `b`, `c` coordinates are exact. -/
def OnSeg (s : Box) (p : Point) : Prop :=
  s.1.y ≤ p.y ∧ p.y ≤ s.2.y ∧
  (p.b : ℤ) * ((s.2.y : ℤ) - s.1.y) = s.1.b * ((s.2.y : ℤ) - p.y) + s.2.b * ((p.y : ℤ) - s.1.y) ∧
  (p.c : ℤ) * ((s.2.y : ℤ) - s.1.y) = s.1.c * ((s.2.y : ℤ) - p.y) + s.2.c * ((p.y : ℤ) - s.1.y)

/-- Componentwise divisibility by `2^k`. -/
def Dv (k : ℕ) (p : Point) : Prop := 2^k ∣ p.y ∧ 2^k ∣ p.b ∧ 2^k ∣ p.c

/-- A box inside one table piece whose endpoints are exact and divisible by `2^k`. -/
def Good (k : ℕ) (x : Box) : Prop :=
  ∃ s ∈ pieces, OnSeg s x.1 ∧ OnSeg s x.2 ∧ x.1.y ≤ x.2.y ∧ Dv k x.1 ∧ Dv k x.2

theorem Dv.mono {k : ℕ} {p : Point} (h : Dv (k+1) p) : Dv k p := by
  have d : 2^k ∣ 2^(k+1) := pow_dvd_pow 2 (Nat.le_succ k)
  exact ⟨d.trans h.1, d.trans h.2.1, d.trans h.2.2⟩

theorem Good.mono {k : ℕ} {x : Box} (h : Good (k+1) x) : Good k x := by
  obtain ⟨s,hs,h1,h2,hle,d1,d2⟩ := h
  exact ⟨s,hs,h1,h2,hle,d1.mono,d2.mono⟩

/-- Halving a sum of two multiples of `2^(k+1)` is exact. -/
theorem half_exact {k a b : ℕ} (ha : 2^(k+1) ∣ a) (hb : 2^(k+1) ∣ b) :
    2 * ((a+b)/2) = a+b ∧ 2^k ∣ (a+b)/2 := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  have e : 2^(k+1)*u + 2^(k+1)*v = 2 * (2^k*(u+v)) := by ring
  rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
  exact ⟨rfl, Dvd.intro _ rfl⟩

/-- The midpoint of a divisible box is exact. -/
theorem mid_exact {k : ℕ} {x : Box} (h1 : Dv (k+1) x.1) (h2 : Dv (k+1) x.2) :
    2 * (mid x).y = x.1.y + x.2.y ∧ 2 * (mid x).b = x.1.b + x.2.b ∧
      2 * (mid x).c = x.1.c + x.2.c ∧ Dv k (mid x) := by
  obtain ⟨ey,dy⟩ := half_exact h1.1 h2.1
  obtain ⟨eb,db⟩ := half_exact h1.2.1 h2.2.1
  obtain ⟨ec,dc⟩ := half_exact h1.2.2 h2.2.2
  exact ⟨ey,eb,ec,dy,db,dc⟩

/-- The exact midpoint of two points on a segment lies on that segment. -/
theorem OnSeg.mid {s : Box} {p q m : Point} (hp : OnSeg s p) (hq : OnSeg s q)
    (ey : 2 * m.y = p.y + q.y) (eb : 2 * m.b = p.b + q.b) (ec : 2 * m.c = p.c + q.c) :
    OnSeg s m := by
  obtain ⟨p1,p2,pb,pc⟩ := hp
  obtain ⟨q1,q2,qb,qc⟩ := hq
  have ey' : (2:ℤ) * m.y = p.y + q.y := by exact_mod_cast ey
  have eb' : (2:ℤ) * m.b = p.b + q.b := by exact_mod_cast eb
  have ec' : (2:ℤ) * m.c = p.c + q.c := by exact_mod_cast ec
  refine ⟨by omega, by omega, ?_, ?_⟩
  · apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination pb + qb + ((s.2.y:ℤ) - s.1.y) * eb' + ((s.1.b:ℤ) - s.2.b) * ey'
  · apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination pc + qc + ((s.2.y:ℤ) - s.1.y) * ec' + ((s.1.c:ℤ) - s.2.c) * ey'

/-- **Midpoint compatibility.** Both halves of a `Good (k+1)` box are `Good k`,
and the midpoint is the exact average of the endpoints. -/
theorem Good.halves {k : ℕ} {x : Box} (h : Good (k+1) x) :
    2 * (mid x).y = x.1.y + x.2.y ∧ ∀ a ∈ halves x, Good k a := by
  obtain ⟨s,hs,h1,h2,hle,d1,d2⟩ := h
  obtain ⟨ey,eb,ec,dm⟩ := mid_exact d1 d2
  have hm := OnSeg.mid h1 h2 ey eb ec
  refine ⟨ey, ?_⟩
  intro a ha
  simp only [Light.halves, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨s,hs,h1,hm,show x.1.y ≤ (mid x).y by omega,d1.mono,dm⟩
  · exact ⟨s,hs,hm,h2,show (mid x).y ≤ x.2.y by omega,dm,d2.mono⟩

/-- Every table piece is a `Good 24` box. -/
theorem pieces_dvd : ∀ s ∈ pieces, Dv 24 s.1 ∧ Dv 24 s.2 ∧ s.1.y ≤ s.2.y := by
  unfold Dv
  decide +kernel

theorem OnSeg.left {s : Box} (h : s.1.y ≤ s.2.y) : OnSeg s s.1 :=
  ⟨le_rfl, h, by ring, by ring⟩

theorem OnSeg.right {s : Box} (h : s.1.y ≤ s.2.y) : OnSeg s s.2 :=
  ⟨h, le_rfl, by ring, by ring⟩

theorem pieces_good : ∀ s ∈ pieces, Good 24 s := by
  intro s hs
  obtain ⟨d1,d2,hle⟩ := pieces_dvd s hs
  exact ⟨s,hs,.left hle,.right hle,hle,d1,d2⟩

end CancellativeFive.Light
