module

public import EH26.BandTrack

/-! Scaled displacement in the dense step. A reverse lexicographic
rank works for every pair of tied coordinates, including after deletion. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {t T i j R : Nat} {x y u v : Point}

def key (a b : Cell) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

open Classical in
noncomputable def priority (ys : List Point) (t i : Nat) (x : Point) :=
  (ys.filter (fun z => decide (key (P.square t i x) (P.square t i z)))).length + 1

private theorem count {α : Type} (l : List α) (p q : α → Bool)
    (le : ∀ x, p x → q x) : (l.filter p).length ≤ (l.filter q).length ∧
    ((∃ x ∈ l, ¬p x ∧ q x) → (l.filter p).length < (l.filter q).length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have u := le a
    rw [List.filter_cons,List.filter_cons]
    have e : (∃ x ∈ a::l, ¬p x ∧ q x) ↔ (¬p a ∧ q a) ∨ ∃ x ∈ l, ¬p x ∧ q x := by simp
    rw [e]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> grind

theorem priority_le {ys : List Point} (hx : x ∈ ys) (t i : Nat) :
    1 ≤ P.priority ys t i x ∧ P.priority ys t i x ≤ ys.length := by
  classical
  unfold priority
  refine ⟨Nat.succ_pos _,List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,?_⟩⟩
  simp [key]

theorem priority_lt {ys : List Point} (hx : x ∈ ys) (h : key (P.square t i y) (P.square t i x)) :
    P.priority ys t i x < P.priority ys t i y := by
  classical
  apply Nat.succ_lt_succ
  refine (count ys _ _ ?_).2 ⟨x,hx,by simp [key],decide_eq_true h⟩
  intro z hz
  simp only [decide_eq_true_eq] at hz ⊢
  unfold key at *
  omega

/-- Ranks are doubled. Use a loss allowance of one in the lower
test after scaling by the fine grid size. -/
def Moved (t T i R j : Nat) (x u : Point) :=
  P.bin t i x = P.bin t i u ∧
  2*((R^j:Nat):Rat) - 1 ≤ (T:Rat)*(P.rank i u - P.rank i x) ∧
  2*((T:Rat)*(P.rank i u - P.rank i x)) ≤ (R:Rat)*((R^j:Nat):Rat)

theorem nested (ht : 0 < t) (hT : 0 < T) (mul : t ∣ T)
    (hu : u ∈ P.xs) (hv : v ∈ P.xs)
    (lt : P.bin t i u < P.bin t i v) : P.bin T i u < P.bin T i v := by
  obtain ⟨n,rfl⟩ := mul
  have npos : 0 < n := Nat.pos_of_mul_pos_left hT
  let b := P.bin t i v * n
  have q : (b:Rat) = (P.bin t i v:Rat)*n := Rat.natCast_mul ..
  have e := Rat.natCast_le_natCast.mpr (show P.bin t i u + 1 ≤ P.bin t i v from lt)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at e
  have u' := Rat.mul_lt_mul_of_pos_right
    (show (t:Rat)*P.rank i u < 2*(P.bin t i v:Rat) by
      have := (P.range hu ht i).2.2; grind) (Rat.natCast_pos.mpr npos)
  have v' := Rat.mul_le_mul_of_nonneg_right (P.range hv ht i).2.1 (Rat.natCast_nonneg (a:=n))
  have a := (P.range hu hT i).2.1
  have c := (P.range hv hT i).2.2
  rw [Rat.natCast_mul] at a c
  have l : P.bin (t*n) i u < b := Rat.natCast_lt_natCast.mp (by grind)
  have r : b < P.bin (t*n) i v + 1 := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_add,Rat.natCast_ofNat]; grind)
  omega

private theorem gain {x y u v l r a b c m : Rat}
    (e : a*c ≤ b) (p : 4 ≤ b) (l₁ : 2*(m*(u-x)) ≤ c*a)
    (l₂ : 2*b-1 ≤ m*(v-y)) (z : m*x < m*y)
    (w : 2*l ≤ m*u) (q : m*v < 2*(r+1)) : l < r := by grind

theorem shifted {j' : Nat} (ht : 0 < t) (hT : 0 < T) (mul : t ∣ T) (big : 4 ≤ R)
    (hu : u ∈ P.xs) (hv : v ∈ P.xs) (xy : P.rank i x < P.rank i y)
    (le : P.bin t i x ≤ P.bin t i y) (order : P.bin t i x = P.bin t i y → j < j')
    (a : P.Moved t T i R j x u) (b : P.Moved t T i R j' y v) :
    P.bin T i u < P.bin T i v := by
  by_cases tie : P.bin t i x = P.bin t i y
  · have h := order tie
    have e := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (n:=R) (by omega) h)
    rw [Nat.pow_succ,Rat.natCast_mul] at e
    have p : 4 ≤ ((R^j':Nat):Rat) := Rat.natCast_le_natCast.mpr
      (Nat.le_trans big (by simpa using Nat.pow_le_pow_right (n:=R) (by omega) (show 1 ≤ j' by omega)))
    have l := a.2.2
    have r := b.2.1
    have z := Rat.mul_lt_mul_of_pos_left xy (Rat.natCast_pos.mpr hT)
    have w := (P.range hu hT i).2.1
    have q := (P.range hv hT i).2.2
    exact Rat.natCast_lt_natCast.mp (gain e p l r z w q)
  apply P.nested ht hT mul hu hv
  rw [← a.1,← b.1]
  omega

theorem strict_shift {ys : List Point} (ht : 0 < t) (hT : 0 < T)
    (mul : t ∣ T) (big : 4 ≤ R)
    (hx : x ∈ P.xs) (hy : y ∈ P.xs) (hu : u ∈ P.xs) (hv : v ∈ P.xs)
    (mx : x ∈ ys) (my : y ∈ ys) (sep : P.Separated t i x y)
    (a : ∀ r ∈ [i,i+1], P.Moved t T r R (P.priority ys t i x) x u)
    (b : ∀ r ∈ [i,i+1], P.Moved t T r R (P.priority ys t i y) y v) :
    Strict (P.square T i u) (P.square T i v) := by
  have w := (F.change i x y).mpr sep.1
  have q := P.directions ht hx hy sep.1
  have ne := sep.2
  simp only [square,ne_eq,Prod.mk.injEq] at ne
  constructor
  · apply P.shifted ht hT mul big hu hv (P.strict_rank hx hy w.1) q.1 _
      (a i (by simp)) (b i (by simp))
    intro tie
    apply P.priority_lt mx
    unfold key square; dsimp; omega
  · apply P.shifted ht hT mul big hv hu (P.strict_rank hy hx w.2) q.2 _
      (b (i+1) (by simp)) (a (i+1) (by simp))
    intro tie
    apply P.priority_lt my
    unfold key square; dsimp; omega

end EH26.Band.Posterior
