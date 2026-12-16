module

public import EK.FracData
public import EK.Pack4

@[expose] public section


open EK.Finite EK.Large.Pack4
noncomputable section
namespace EK.Large

def Factor.val (a : Factor) (r : ℝ) : ℝ :=
  let k := 64+r
  match a with
  | .K => k
  | .N => 4*k+1
  | .P => 4*k-1
  | .Q => 4*k-2
  | .E => 3*k+1
  | .I => k+1
  | .T => 3*k-1
  | .U => 8*k^2-2

theorem Factor.pos (a : Factor) {r : ℝ} (hr : 0 ≤ r) : 0 < a.val r := by
  cases a <;> simp only [Factor.val] <;> nlinarith [sq_nonneg r]

def value (l : List Factor) (r : ℝ) := (l.map fun a => a.val r).prod

private lemma value_pos (l : List Factor) {r : ℝ} (hr : 0 ≤ r) : 0 < value l r := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    rw [show value (a::l) r = a.val r * value l r by simp [value]]
    exact mul_pos (a.pos hr) ih

private lemma diff_eq (l m : List Factor) : Frac.diff l m = l.diff m := by
  induction m generalizing l with
  | nil => rfl
  | cons a m ih => rw [Frac.diff, ih, List.diff_cons]

private lemma value_diff (l m : List Factor) (r : ℝ) :
    value l r * value (Frac.diff m l) r = value m r * value (Frac.diff l m) r := by
  rw [diff_eq,diff_eq]
  have he : (l ++ m.diff l).Perm (m ++ l.diff m) := by
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_append, List.count_diff]
    omega
  simpa [value] using (he.map (fun a => a.val r)).prod_eq

abbrev Degree := ℕ × ℕ × ℕ

def Holds (x y z r : ℝ) (p : Frac) (d : Degree) (f : ℝ) : Prop :=
  0 ≤ r → Rep x y z r p.num (d.1,d.2.1,d.2.2,p.deg) (f*value p.den r)

namespace Holds
variable {x y z r f g : ℝ} {p q : Frac} {d e : Degree}

theorem pos (h : Holds x y z r p (4,4,4) f) (hp : p.passes = true)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (hr : 0 ≤ r) :
    0 < f :=
  pos_of_mul_pos_left ((h hr).pos hp hx hy hz hr) (value_pos _ hr).le

theorem one (x y z r : ℝ) : Holds x y z r (Frac.lit 0) (0,0,0) 1 := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.one x y z r

theorem X (x y z r : ℝ) : Holds x y z r (Frac.lit 1) (1,0,0) x := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.X x y z r

theorem Y (x y z r : ℝ) : Holds x y z r (Frac.lit 5) (0,1,0) y := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.Y x y z r

theorem Z (x y z r : ℝ) : Holds x y z r (Frac.lit 25) (0,0,1) z := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.Z x y z r

theorem oX (x y z r : ℝ) : Holds x y z r (Frac.lit 0) (1,0,0) (1-x) := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.oX x y z r

theorem oY (x y z r : ℝ) : Holds x y z r (Frac.lit 0) (0,1,0) (1-y) := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.oY x y z r

theorem oZ (x y z r : ℝ) : Holds x y z r (Frac.lit 0) (0,0,1) (1-z) := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.oZ x y z r

theorem R (x y z r : ℝ) : Holds x y z r (Frac.R) (0,0,0) r := by
  intro _
  simpa only [Frac.lit, Frac.R, value, List.map_nil, List.prod_nil, mul_one] using Rep.R x y z r

theorem mul (h : Holds x y z r p d f) (k : Holds x y z r q e g) :
    Holds x y z r (p*q) (d+e) (f*g) := by
  intro hr
  rw [show f*g*value (p*q).den r = (f*value p.den r)*(g*value q.den r) by
    change f*g*value (p.den ++ q.den) r = _
    simp only [value,List.map_append,List.prod_append]; ring]
  exact (h hr).mul (k hr)

theorem scale (h : Holds x y z r p d f) (c : Rat) :
    Holds x y z r (p.scale c) d ((c:ℝ)*f) := by
  intro hr
  rw [mul_assoc]
  exact (h hr).sc c

theorem sc (h : Holds x y z r p d f) (c : Rat) :
    Holds x y z r (p.scale c) d ((c:ℝ)*f) := h.scale c

theorem divF (h : Holds x y z r p d f) (a : Factor) :
    Holds x y z r (p.divF a) d (f/a.val r) := by
  intro hr
  rw [show f/a.val r*value (p.divF a).den r = f*value p.den r by
    simp only [Frac.divF,value,List.map_cons,List.prod_cons]
    rw [← mul_assoc,div_mul_cancel₀ _ (a.pos hr).ne']]
  exact h hr

theorem factor (x y z r : ℝ) (a : Factor) :
    Rep x y z r a.poly (0,0,0,a.deg) (a.val r) := by
  have h := Rep.one x y z r
  have k := Rep.R x y z r
  cases a <;> simp only [Factor.poly, Factor.deg, Factor.val]
  · convert (h.sc 64).addMax k using 1 <;> first | rfl | (push_cast; ring)
  · convert (h.sc 257).addMax (k.sc 4) using 1 <;> first | rfl | (push_cast; ring)
  · convert (h.sc 255).addMax (k.sc 4) using 1 <;> first | rfl | (push_cast; ring)
  · convert (h.sc 254).addMax (k.sc 4) using 1 <;> first | rfl | (push_cast; ring)
  · convert (h.sc 193).addMax (k.sc 3) using 1 <;> first | rfl | (push_cast; ring)
  · convert (h.sc 65).addMax k using 1 <;> first | rfl | (push_cast; ring)
  · convert (h.sc 191).addMax (k.sc 3) using 1 <;> first | rfl | (push_cast; ring)
  · convert ((h.sc 32766).addMax (k.sc 1024)).addMax ((Rep.powR x y z r 2).sc 8) using 1 <;> first | rfl | (push_cast; ring)

theorem extend (h : Holds x y z r p d f) (l : List Factor) :
    Holds x y z r (p.extend l) d f := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    intro hr
    rw [show f * value (p.extend (a::l)).den r =
        (f*value (p.extend l).den r)*a.val r by
      simp only [Frac.extend,value,List.map_cons,List.prod_cons]; ring]
    exact (ih hr).mul (factor x y z r a)

private lemma value_extend (p : Frac) (l : List Factor) (r : ℝ) :
    value (p.extend l).den r = value p.den r * value l r := by
  induction l with
  | nil => simp [value,Frac.extend]
  | cons a l ih =>
    simp only [Frac.extend,value,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    ring

theorem add (h : Holds x y z r p d f) (k : Holds x y z r q d g) :
    Holds x y z r (p+q) d (f+g) := by
  intro hr
  have t := ((h.extend (Frac.diff q.den p.den)) hr).addMax ((k.extend (Frac.diff p.den q.den)) hr)
  rw [value_extend,value_extend, ← value_diff p.den q.den] at t
  rw [show (p+q).den = (p.extend (Frac.diff q.den p.den)).den from rfl, value_extend, add_mul]
  exact t

end Holds
end EK.Large
