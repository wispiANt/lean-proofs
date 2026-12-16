module
public import UI3.Base

@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

structure Slot (d K : Type*) [Fintype d] [DecidableEq d] [RCLike K] (t : ℝ) where
  k : Mat d K
  h : Mat d K
  u : Mat d K
  v : Mat d K
  kp : 0 ≤ k
  hp : 0 ≤ h
  up : 0 ≤ u
  vp : 0 ≤ v
  bp : 0 ≤ t • (1 : Mat d K) - k
  wp : 0 ≤ t • (1 : Mat d K) - k + h - (u+v)
  kh : k*h = 0
  kb : 0 ≤ k*(t • (1 : Mat d K) - k)

variable {t : ℝ}
namespace Slot
variable (a b c : Slot d K t)
def B := t • (1 : Mat d K) - a.k
def X := a.B + a.h
def D := a.u + a.v
def W := a.X - a.D
def J := t • (1 : Mat d K) + a.h - a.u
def budget := tr (a.D * (a.X*a.X)) + 2*t*tr (a.D*a.k) +
  tr (a.W*(a.h*a.h)) + t*tr (a.W*a.h) + t*tr (a.D*a.W)

def phi₂ (X Y Z : Mat d K) :=
  (X-Y)*(X-Y) + (X-Z)*(X-Z) - ((Y-Z)*(Y-Z) + (Y-Z)*(Y-Z))

def score := tr ((a.u-a.v)*phi₂ a.X b.X c.X)
def gap := 2 * a.budget - a.score b c

def extra :=
  t*(3640*tr (a.h*b.h) + 3936*tr (a.h*a.v) + 1632*tr (a.h*a.W)) +
  (8000*tr (a.k*a.B*a.u) + 3640*tr (a.k*a.B*b.h) +
   6104*tr (a.k*a.B*b.u) + 12800*tr (a.k*a.B*b.v))

lemma extra_nn (ht : 0 ≤ t) : 0 ≤ a.extra b := by
  unfold extra
  have := tr_prod a.hp b.hp
  have := tr_prod a.hp a.vp
  have := tr_prod a.hp a.wp
  have := tr_prod a.kb a.up
  have := tr_prod a.kb b.hp
  have := tr_prod a.kb b.up
  have := tr_prod a.kb b.vp
  unfold W X B D
  positivity

def sym (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :=
  f a b c + f a c b + f b c a + f b a c + f c a b + f c b a
variable (f g : Slot d K t → Slot d K t → Slot d K t → ℝ)
lemma sym_add : sym a b c (fun x y z => f x y z + g x y z) =
    sym a b c f + sym a b c g := by unfold sym; ring
lemma sym_sub : sym a b c (fun x y z => f x y z - g x y z) =
    sym a b c f - sym a b c g := by unfold sym; ring
lemma sym_mul (r : ℝ) : sym a b c (fun x y z => r * f x y z) =
    r * sym a b c f := by unfold sym; ring
lemma sym_zero : sym a b c (fun _ _ _ => 0) = 0 := by simp [sym]
lemma sym_rot (A B C : Slot d K t → Slot d K t → Slot d K t → Mat d K) :
    sym a b c (fun x y z => tr (A x y z * (B x y z * C x y z))) =
    sym a b c (fun x y z => tr (B x y z * (C x y z * A x y z))) := by
  congr 1
  funext x y z
  exact rot ..

lemma adjk : a.kᴴ = a.k := herm a.kp
lemma adjh : a.hᴴ = a.h := herm a.hp
lemma adju : a.uᴴ = a.u := herm a.up
lemma adjv : a.vᴴ = a.v := herm a.vp

lemma vanish (A : Mat d K) : tr (a.h * (a.k*A)) = 0 := by
  have e : a.h*a.k = 0 := by simpa [adjk,adjh] using congrArg conjTranspose a.kh
  simp [← Matrix.mul_assoc,e,tr]
lemma vanish' (A : Mat d K) : tr (a.k * (a.h*A)) = 0 := by
  simp [← Matrix.mul_assoc,a.kh,tr]
lemma vanish₂ : tr (a.h*a.k) = 0 := by rw [cyc,a.kh]; simp [tr]
lemma vanish₂' : tr (a.k*a.h) = 0 := by simp [a.kh,tr]

lemma sym_cyc (A B : Slot d K t → Slot d K t → Slot d K t → Mat d K) :
    sym a b c (fun x y z => tr (A x y z * B x y z)) =
    sym a b c (fun x y z => tr (B x y z * A x y z)) := by
  congr 1
  funext x y z
  exact cyc ..
