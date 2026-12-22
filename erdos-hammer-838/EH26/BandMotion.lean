module

public import EH26.BandAdvance

/-! In each coordinate the variation of rank and bin number pays
for excessive motion and changes of coarse bin. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {ys : List Point} {i t T R j U : Nat}

noncomputable def bill (t T i R a : Nat) (z : Point × Point) :=
  (2*T:Rat) * (P.rank i z.2 - P.rank i z.1) +
  ((R:Rat)*a) * ((P.bin t i z.2:Rat) - (P.bin t i z.1:Rat))

private theorem score_bill {x y u v r a m : Rat} (hr : 0 ≤ r) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (le : x ≤ y) (up : u ≤ v) (test : u+1 ≤ v ∨ r*a < 2*(m*(y-x))) :
    r*a ≤ 2*m*(y-x) + r*a*(v-u) := by
  have p := Rat.mul_nonneg hm (show 0 ≤ y-x by grind)
  have q := Rat.mul_nonneg (Rat.mul_nonneg hr ha) (show 0 ≤ v-u by grind)
  rcases test with z|z
  · have := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ v-u by grind) (Rat.mul_nonneg hr ha)
    grind
  grind

theorem paid (sub : ys ⊆ P.xs) (o : P.Sorted ys i) (dom : P.Dominated ys (T*U))
    (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1)
    (pu : 0 < U) (pt : 0 < t) {x y : Point} (pair : (x,y) ∈ slide ys (U*(R^j))) :
    0 ≤ P.bill t T i R (R^j) (x,y) ∧
    (¬P.Moved t T i R j x y → (R:Rat)*((R^j:Nat):Rat) ≤ P.bill t T i R (R^j) (x,y)) := by
  obtain ⟨hx,hy⟩ := belongs pair
  have l := (slide_window pair (P.rank i) o).1
  have u : P.bin t i x ≤ P.bin t i y := by
    by_cases e : x = y
    · rw [e]; exact Nat.le_refl _
    rcases F.total (P.sub.subset (sub hx)) (P.sub.subset (sub hy)) e i with a|a
    · exact P.monotone (sub hx) (sub hy) pt a
    exact False.elim (Rat.not_lt.mpr l (P.strict_rank (sub hy) (sub hx) a))
  have v := Rat.natCast_le_natCast.mpr u
  refine ⟨Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (show 0 ≤ P.rank i y-P.rank i x by grind)) (Rat.mul_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    (show 0 ≤ (P.bin t i y:Rat) - P.bin t i x by grind)),?_⟩
  intro no
  apply score_bill Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg l v
  by_cases e : P.bin t i x = P.bin t i y
  · exact .inr (Rat.not_le.mp (fun bad => no ⟨e,P.jump sub o dom light pu pair,bad⟩))
  have b := Rat.natCast_le_natCast.mpr (show P.bin t i x + 1 ≤ P.bin t i y by omega)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at b
  exact .inl b

private theorem bound_bill {x y m r a t h : Rat} (hm : 0 ≤ m) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hh : 0 ≤ h) (le : r*a*t ≤ m) (p : x ≤ h*2) (q : y ≤ h*t) :
    2*m*x + r*a*y ≤ 5*m*h := by
  have b := Rat.mul_le_mul_of_nonneg_left p hm
  have c := Rat.mul_le_mul_of_nonneg_left q (Rat.mul_nonneg hr ha)
  have d := Rat.mul_le_mul_of_nonneg_right le hh
  grind

theorem bill_total (sub : ys ⊆ P.xs) (pt : 0 < t) {a : Nat} (room : R*a*t ≤ T) (i h : Nat) :
    total (slide ys h) (P.bill t T i R a) ≤ 5*(T:Rat)*h := by
  have rank := slide_sum (ys:=ys) h (P.rank i) 2 (by decide) (fun x hx =>
    ⟨Rat.le_of_lt (P.bounds (sub hx) i).1,Rat.le_of_lt (P.bounds (sub hx) i).2⟩)
  have bins := slide_sum (ys:=ys) h (fun x => (P.bin t i x:Rat)) t
    Rat.natCast_nonneg (fun x hx =>
      ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr (Nat.le_of_lt (P.range (sub hx) pt i).1)⟩)
  have e := Rat.natCast_le_natCast.mpr room
  rw [Rat.natCast_mul,Rat.natCast_mul] at e
  unfold bill
  rw [total_add,total_mul,total_mul]
  exact bound_bill Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    Rat.natCast_nonneg e rank bins

end EH26.Band.Posterior
