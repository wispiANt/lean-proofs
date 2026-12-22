module

public import EH26.SlackLimit

/-! Real chains with one representative per visited cell.
Each path and the law of paths are partitions, so rounding endpoints
preserves normalization exactly. The posterior will change. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P : Posterior F}

structure Layout (P : Posterior F) (t i : Nat) where
  grid : 0 < t
  active : i < F.q
  ids : List Nat
  left : Nat → R
  right : Nat → R
  nonempty : ∀ j ∈ ids, left j < right j
  law : Tiles left right ids 0 1
  path : Nat → List Point
  legal : ∀ j ∈ ids, path j ⊆ P.xs
  order : ∀ j ∈ ids, ((path j).map (P.square t i)).Pairwise Strict
  lo : Cell → R
  hi : Cell → R
  tight : ∀ j ∈ ids, Tiles lo hi ((path j).map (P.square t i)) 0 1
  pos : ∀ x ∈ P.xs, lo (P.square t i x) < hi (P.square t i x)
  lower : ∀ x ∈ P.xs, 0 ≤ lo (P.square t i x)
  upper : ∀ x ∈ P.xs, hi (P.square t i x) ≤ 1
  apart : ∀ x ∈ P.xs, ∀ y ∈ P.xs, P.Cross t i x y →
    hi (P.square t i x) ≤ lo (P.square t i y)
  canonical : ∀ x ∈ P.xs, ∀ y ∈ P.xs, (∀ z ∈ P.xs, P.Cross t i z x ↔ P.Cross t i z y) →
    lo (P.square t i x) = lo (P.square t i y)
  balance : ∀ x ∈ P.xs, (hi (P.square t i x) - lo (P.square t i x)) *
    sumR ids (fun j => (right j - left j) * R.rat (bit (x ∈ path j))) = R.rat (P.μ x)

namespace Layout
variable (A : Layout P t i)

def cells (j : Nat) := (A.path j).map (P.square t i)
def prob (n j : Nat) := near (A.right j) n - near (A.left j) n
def u (n : Nat) (c : Cell) := near (A.hi c) n - near (A.lo c) n
def mass (n : Nat) (x : Point) := A.u n (P.square t i x) *
  total A.ids (fun j => A.prob n j * bit (x ∈ A.path j))

theorem tends {x} (hx : x ∈ P.xs) : Approaches (fun n => A.mass n x) (R.rat (P.μ x)) := by
  rw [← A.balance x hx]
  exact ((Approaches.approx _).sub (Approaches.approx _)).mul
    (Approaches.sum (f:=fun n j => A.prob n j * bit (x ∈ A.path j)) fun j _ =>
      ((Approaches.approx _).sub (Approaches.approx _)).mul (Approaches.fixed _))

theorem weights (n : Nat) : total A.ids (A.prob n) = 1 := by
  simpa only [prob,near_one,near_zero,show (1:Rat)-0=1 by grind] using! A.law.round n

theorem tiled (n : Nat) {j : Nat} (hj : j ∈ A.ids) : total (A.cells j) (A.u n) = 1 := by
  simpa only [u,cells,near_one,near_zero,show (1:Rat)-0=1 by grind] using! (A.tight j hj).round n

theorem nd {j : Nat} (hj : j ∈ A.ids) : (A.cells j).Nodup :=
  (A.order j hj).imp (R:=Strict) fun h => Nat.ne_of_lt h.1 ∘ congrArg Prod.fst

theorem restricted {j : Nat} (hj : j ∈ A.ids) (f : Point → Rat) :
    total P.xs (fun x => bit (x ∈ A.path j) * f x) = total (A.path j) f := by
  have d : (A.path j).Nodup := (List.pairwise_map.mp (A.order j hj)).imp (fun h => Nat.ne_of_lt h.1 ∘ congrArg (fun x => (P.square t i x).1))
  have e (x : Point) : total (A.path j) (fun y => bit (x = y)) = bit (x ∈ A.path j) := by
    by_cases h : x ∈ A.path j
    · rw [single d h,bit_yes h]
    have z : total (A.path j) (fun y => bit (x = y)) = total (A.path j) (fun _ => 0) :=
      total_eq _ _ _ fun y hy => bit_no (fun a => h (a ▸ hy))
    rw [z,total_const,Rat.mul_zero,bit_no h]
  simp only [← e,← total_right]
  rw [total_swap]
  apply total_eq
  intro y hy
  have h : (fun x => bit (x = y)*f x) = (fun x => bit (y = x)*f x) := by
    funext x; rw [eq_comm (a:=x) (b:=y)]
  rw [h,delta (F.valid.sub P.sub).order.nd (A.legal j hj hy)]

theorem marginal (n : Nat) (f : Point → Rat) :
    total P.xs (fun x => A.mass n x * f x) =
      total A.ids (fun j => A.prob n j *
        total (A.path j) (fun y => A.u n (P.square t i y)*f y)) := by
  have e (x : Point) : A.mass n x * f x = total A.ids
      (fun j => A.prob n j * (bit (x ∈ A.path j) * (A.u n (P.square t i x)*f x))) := by
    simp only [← Rat.mul_assoc,total_right,mass]
    grind
  rw [total_eq _ _ _ (fun x _ => e x),total_swap]
  apply total_eq
  intro j hj
  rw [total_mul,A.restricted hj]

theorem normal (n : Nat) : total P.xs (A.mass n) = 1 := by
  have h := A.marginal n (fun _ => 1)
  simp only [Rat.mul_one] at h
  rw [h,← A.weights n]
  apply total_eq
  intro j hj
  have z := A.tiled n hj
  unfold cells at z
  rw [map_total,z,Rat.mul_one]

theorem balanced (n : Nat) (c : Cell) :
    total P.xs (fun x => A.mass n x * bit (P.square t i x = c)) =
      A.u n c * total A.ids (fun j => A.prob n j * bit (c ∈ A.cells j)) := by
  rw [A.marginal,← total_mul]
  apply total_eq
  intro j hj
  have e : total (A.path j) (fun y => A.u n (P.square t i y)*bit (P.square t i y = c)) =
      total (A.cells j) (fun z => bit (c = z)*A.u n z) := by
    rw [cells,mapped]
    exact total_eq _ _ _ fun x _ => by rw [eq_comm (a:=c) (b:=P.square t i x),Rat.mul_comm]
  rw [e]
  by_cases h : c ∈ A.cells j
  · rw [delta (A.nd hj) h,bit_yes h]; grind
  have z : total (A.cells j) (fun y => bit (c = y)*A.u n y) =
      total (A.cells j) (fun _ => 0) := total_eq _ _ _ fun y hy => by
        rw [bit_no (show c ≠ y from fun a => h (a ▸ hy)),Rat.zero_mul]
  rw [z,total_const,bit_no h]; grind

end Layout
end EH26.Slack
