module

public import EH26.GeoRealMin

/-!
Horizontal affine shears with rational parameter in (-1,1). They preserve
strict determinant signs and take approximate hull witnesses to
approximate hull witnesses, even for configurations with vertical pairs.
-/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

structure Parameter where
  t : Rat
  lo : -1 < t
  hi : t < 1

def Parameter.reverse (u : Parameter) : Parameter :=
  ⟨-u.t,by have := u.hi; grind,by have := u.lo; grind⟩

def push (u : Parameter) (p : Point) : Point := ⟨p.x + u.t*p.y,p.y⟩

theorem Cauchy.scale (u : Parameter) {a : Nat → Rat} (h : Cauchy a) :
    Cauchy (fun n => u.t * a n) := by
  intro ε he
  obtain ⟨N,t⟩ := h ε he
  refine ⟨N,?_⟩
  intro i hi j hj
  have a' := t j hj i hi
  have p := small_product (show (0 : Rat) < 1 by decide) u.lo u.hi
    (show -ε < a i-a j by grind) (t i hi j hj)
  grind

def shear (u : Parameter) (p : Pt) : Pt :=
  ⟨fun n => push u (sample n p),p.cx.add (p.cy.scale u),p.cy⟩

theorem undo (u : Parameter) (p : Pt) : shear u.reverse (shear u p) = p := by
  have eq : (shear u.reverse (shear u p)).atN = p.atN := by
    funext n
    change push u.reverse (push u (p.atN n)) = p.atN n
    cases p.atN n
    simp only [push,Parameter.reverse,Point.mk.injEq]
    grind
  exact (show ∀ a b : Pt, a.atN = b.atN → a = b from by
    intro a b
    cases a;cases b
    simp) _ _ eq

theorem shear_sign (u : Parameter) (d : Dir) (a b c : Pt) :
    Sign d (shear u a) (shear u b) (shear u c) ↔ Sign d a b c := by
  unfold Sign
  have e : (fun n => signed d (sample n (shear u a)) (sample n (shear u b))
      (sample n (shear u c))) =
      (fun n => signed d (sample n a) (sample n b) (sample n c)) := by
    funext n
    cases d <;> simp only [sample,shear,push,signed,det] <;> grind
  rw [e]

theorem push_inj (u : Parameter) {a b : Point} (e : push u a = push u b) : a = b := by
  cases a;cases b
  simp only [push,Point.mk.injEq] at e ⊢
  grind

theorem push_mix (u : Parameter) (t : Rat) (p q : Point) :
    push u (mix t p q) = mix t (push u p) (push u q) := by
  simp only [push,mix,Point.mk.injEq]
  grind

theorem push_hull (u : Parameter) {A B : Region} (f : ∀ p, A p → B (push u p))
    {p : Point} (h : Hull A p) : Hull B (push u p) := by
  induction h with
  | vertex hp => exact .vertex (f _ hp)
  | join _ _ lo hi a b => rw [push_mix]; exact .join a b lo hi

theorem InHull.shear_forward {xs : List Pt} {p : Pt} (h : InHull xs p) (u : Parameter) :
    InHull (xs.map (shear u)) (shear u p) := by
  intro ε he
  have e := Rat.div_mul_cancel (a:=ε) (show (2:Rat) ≠ 0 by decide)
  apply (h (ε/2) (by grind)).mono
  rintro i ⟨q,hq,near⟩
  refine ⟨push u q,push_hull u ?_ hq,?_⟩
  · rintro z ⟨m,n⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    exact ⟨List.mem_map_of_mem (List.mem_map_of_mem hr),fun eq => n (push_inj u eq)⟩
  · change Near ε (push u (sample i p)) _
    obtain ⟨a,b,c,d⟩ := near
    have x := small_product (show (0:Rat) < 1 by decide) u.lo u.hi c d
    have y := small_product (show (0:Rat) < 1 by decide) u.reverse.lo u.reverse.hi c d
    simp only [Parameter.reverse] at y
    simp only [Near,push]
    grind

theorem shear_hull (xs : List Pt) (p : Pt) (u : Parameter) :
    InHull (xs.map (shear u)) (shear u p) ↔ InHull xs p := by
  refine ⟨?_,fun h => h.shear_forward u⟩
  intro h
  simpa [List.map_map,Function.comp_def,undo] using h.shear_forward u.reverse

theorem shear_extreme (xs : List Pt) (u : Parameter) :
    Extreme (xs.map (shear u)) ↔ Extreme xs := by
  constructor
  · exact fun h p hp e => h _ (List.mem_map_of_mem hp) (e.shear_forward u)
  · intro h p hp e
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h q hq ((shear_hull _ _ _).mp e)

theorem shear_count (xs : List Pt) (u : Parameter) :
    convexCount (xs.map (shear u)) = convexCount xs := by
  unfold convexCount
  rw [subsets_map]
  symm
  apply filtered_length
  intro ys _
  simp [shear_extreme]

end EH26.Geo.RealPlane
