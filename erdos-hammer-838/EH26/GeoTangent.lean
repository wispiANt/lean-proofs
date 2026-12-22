module

public import EH26.GeoBoundary

/-! A common supporting bridge, with strict turns on the retained and
discarded portions of both chains. No generic-slope tie-breaking needed. -/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry

def intercept (d : Dir) (m : Rat) (p : Point) := height d p - m*p.x

variable {d : Dir} {a b c : Point} {m : Rat} {xs ys zs : List Point}

private theorem cross_iff (ab : a.x < b.x) :
    (slant d a b < m ↔ intercept d m b < intercept d m a) ∧
    (m < slant d a b ↔ intercept d m a < intercept d m b) ∧
    (slant d a b = m ↔ intercept d m a = intercept d m b) := by
  have p : 0 < b.x-a.x := by grind
  unfold slant intercept
  have u := Rat.div_mul_cancel (a:=height d b-height d a) (Rat.ne_of_gt p)
  rw [Rat.lt_div_iff p,Rat.div_lt_iff p]
  have cancel : (height d b-height d a)/(b.x-a.x) = m ↔
      height d b-height d a = m*(b.x-a.x) := by
    constructor
    · intro h; rw [h] at u; exact u.symm
    · intro h; rw [h,Rat.mul_div_cancel (Rat.ne_of_gt p)]
  rw [cancel]
  grind

private theorem intercept_ne (v : Valid zs) (ha : a ∈ zs) (hb : b ∈ zs) (hc : c ∈ zs)
    (ab : a.x < b.x) (bc : b.x < c.x)
    (u : intercept d m a = intercept d m b) (w : intercept d m b = intercept d m c) :
    False := by
  have eq := ((cross_iff ab).2.2.mpr u).trans ((cross_iff bc).2.2.mpr w).symm
  have ne := v.general _ ha _ hb _ hc ab bc
  cases d <;> simp only [slant,height,slope,Rat.div_def] at eq ne <;> grind

structure Tangent (d : Dir) (xs ys : List Point) (u v : Point) : Prop where
  left : u ∈ xs
  right : v ∈ ys
  keepLeft : ∀ a ∈ xs, a.x < u.x → slant d a u < slant d u v
  loseLeft : ∀ a ∈ xs, u.x < a.x → slant d u v < slant d u a
  loseRight : ∀ b ∈ ys, b.x < v.x → slant d b v < slant d u v
  keepRight : ∀ b ∈ ys, v.x < b.x → slant d u v < slant d v b

theorem tangent (valid : Valid zs) (l : xs ⊆ zs) (r : ys ⊆ zs)
    (left : xs ≠ []) (right : ys ≠ []) (sep : ∀ x ∈ xs, ∀ y ∈ ys, x.x < y.x) (d : Dir) :
    ∃ u v, Tangent d xs ys u v := by
  have best (x : Point) : ∃ y ∈ ys, ∀ b ∈ ys, slant d x y ≤ slant d x b := by
    obtain ⟨y,hy,w⟩ := maximum ys (fun b => -slant d x b) right
    exact ⟨y,hy,fun b hb => by have := w b hb; grind⟩
  let f := fun x => (best x).choose
  obtain ⟨u,hu,top⟩ := maximum xs (fun x => slant d x (f x)) left
  let v := f u
  have hv : v ∈ ys := (best u).choose_spec.1
  let m := slant d u v
  let I := intercept d m
  have uv := sep u hu v hv
  have eq : I u = I v := (cross_iff uv).2.2.mp rfl
  have upper (b) (hb : b ∈ ys) : I u ≤ I b := by
    have le : m ≤ slant d u b := (best u).choose_spec.2 b hb
    exact Rat.not_lt.mp (fun bad => Rat.not_lt.mpr le ((cross_iff (sep u hu b hb)).1.mpr bad))
  have lower (a) (ha : a ∈ xs) : I u ≤ I a := by
    have le : slant d a (f a) ≤ m := top a ha
    have hy : f a ∈ ys := (best a).choose_spec.1
    exact Rat.le_trans (upper _ hy) (Rat.not_lt.mp fun bad =>
      Rat.not_lt.mpr le ((cross_iff (sep a ha _ hy)).2.1.mpr bad))
  refine ⟨u,v,hu,hv,?_,?_,?_,?_⟩
  · intro a ha au
    have ne : I a ≠ I u := fun e => intercept_ne valid (l ha) (l hu) (r hv) au uv e eq
    have le := lower a ha
    exact (cross_iff au).1.mpr (show I u < I a by grind)
  · intro a ha ua
    have ne : I u ≠ I a := fun e =>
      intercept_ne valid (l hu) (l ha) (r hv) ua (sep _ ha _ hv) e (e.symm.trans eq)
    have le := lower a ha
    exact (cross_iff ua).2.1.mpr (show I u < I a by grind)
  · intro b hb bv
    have ne : I b ≠ I v := fun e =>
      intercept_ne valid (l hu) (r hb) (r hv) (sep _ hu _ hb) bv (eq.trans e.symm) e
    have le := upper b hb
    exact (cross_iff bv).1.mpr (show I v < I b by grind)
  · intro b hb vb
    have ne : I v ≠ I b := fun e => intercept_ne valid (l hu) (r hv) (r hb) uv vb eq e
    have le := upper b hb
    exact (cross_iff vb).2.1.mpr (show I v < I b by grind)

end EH26.Geo
