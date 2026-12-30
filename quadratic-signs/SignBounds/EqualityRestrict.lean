module
public import SignBounds.Equality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

namespace Rigidity

def put (ι : Fin 4 ↪ Fin n) (σ : Cube 4) (x : Cube n) (y : Cube 4) : Cube n :=
  Function.extend ι (fun i => if y i then σ i else !(σ i)) x

theorem put_head (ι : Fin 4 ↪ Fin n) (σ : Cube 4) (x : Cube n) (y : Cube 4) (i : Fin 4) :
    put ι σ x y (ι i) = if y i then σ i else !(σ i) := ι.injective.extend_apply _ _ _

theorem put_sign (ι : Fin 4 ↪ Fin n) (σ : Cube 4) (x : Cube n) (y : Cube 4) (i : Fin 4) :
    sign (put ι σ x y (ι i)) = sign (σ i) * sign (y i) := by
  rw [put_head]
  cases y i <;> cases σ i <;> norm_num [sign]

def quad (a b c d e f t u v w r : ℝ) (y : Cube 4) : ℝ :=
  t + u * sign (y 0) + v * sign (y 1) + w * sign (y 2) + r * sign (y 3) +
  a * sign (y 0) * sign (y 1) + b * sign (y 0) * sign (y 2) +
  c * sign (y 0) * sign (y 3) + d * sign (y 1) * sign (y 2) +
  e * sign (y 1) * sign (y 3) + f * sign (y 2) * sign (y 3)

/-- Only terms of degrees zero and one in the four head signs depend on the tail. -/
def Restricted (F : Cube n → Cube 4 → ℝ) : Prop :=
  ∃ (a b c d e f : ℝ) (t u v w r : Cube n → ℝ),
    ∀ x y, F x y = quad a b c d e f (t x) (u x) (v x) (w x) (r x) y

theorem Restricted.const (h : Cube n → ℝ) : Restricted (fun x _ => h x) := by
  refine ⟨0,0,0,0,0,0,h,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,?_⟩
  intros; simp [quad]

theorem Restricted.add {F G : Cube n → Cube 4 → ℝ} (hF : Restricted F) (hG : Restricted G) :
    Restricted (fun x y => F x y + G x y) := by
  obtain ⟨a,b,c,d,e,f,t,u,v,w,r,h⟩ := hF
  obtain ⟨a',b',c',d',e',f',t',u',v',w',r',h'⟩ := hG
  refine ⟨a+a',b+b',c+c',d+d',e+e',f+f',t+t',u+u',v+v',w+w',r+r',?_⟩
  intro x y
  simp only [h,h',quad,Pi.add_apply]
  ring

theorem Restricted.sum {α : Type} (s : Finset α) (F : α → Cube n → Cube 4 → ℝ)
    (h : ∀ i, Restricted (F i)) : Restricted (fun x y => ∑ i ∈ s, F i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Restricted.const (fun _ => 0)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem Restricted.line (b : Cube n → ℝ) (i : Fin 4) :
    Restricted (fun x y => b x * sign (y i)) := by
  refine ⟨0, 0, 0, 0, 0, 0, fun _ => 0,
    fun x => if i = 0 then b x else 0, fun x => if i = 1 then b x else 0,
    fun x => if i = 2 then b x else 0, fun x => if i = 3 then b x else 0, ?_⟩
  intro x y
  fin_cases i <;> norm_num [quad]

theorem Restricted.pair (b : ℝ) (i j : Fin 4) :
    Restricted (n := n) (fun _ y => b * sign (y i) * sign (y j)) := by
  let coeff := fun k l => if i = k ∧ j = l ∨ i = l ∧ j = k then b else 0
  refine ⟨coeff 0 1, coeff 0 2, coeff 0 3, coeff 1 2, coeff 1 3, coeff 2 3,
    fun _ => if i = j then b else 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
  intro x y
  have sq (t : Bool) : b * sign t * sign t = b := by cases t <;> simp [sign]
  fin_cases i <;> fin_cases j <;> norm_num [quad, coeff, sq] <;> ring

theorem restricted_centered (B : Mat n) (ι : Fin 4 ↪ Fin n) (σ : Cube 4) :
    Restricted (fun x y => centered B (put ι σ x y)) := by
  unfold centered form
  simp_rw [sub_eq_add_neg]
  refine Restricted.add ?_ (Restricted.const (fun _ => -B.trace))
  refine Restricted.sum _ (fun i x y => ∑ j, sign (put ι σ x y i) * B i j * sign (put ι σ x y j)) ?_
  intro i
  refine Restricted.sum _ (fun j x y => sign (put ι σ x y i) * B i j * sign (put ι σ x y j)) ?_
  intro j
  by_cases hi : ∃ k, ι k = i
  · obtain ⟨k,rfl⟩ := hi
    by_cases hj : ∃ l, ι l = j
    · obtain ⟨l,rfl⟩ := hj
      convert Restricted.pair (n:=n) (sign (σ k) * B (ι k) (ι l) * sign (σ l)) k l using 1
      funext x y
      simp only [put_sign]
      ring
    · convert Restricted.line (fun x : Cube n => sign (σ k) * B (ι k) j * sign (x j)) k using 1
      funext x y
      rw [put_sign]
      simp only [put, Function.extend_apply' _ _ _ hj]
      ring
  · by_cases hj : ∃ l, ι l = j
    · obtain ⟨l,rfl⟩ := hj
      convert Restricted.line (fun x : Cube n => sign (x i) * B i (ι l) * sign (σ l)) l using 1
      funext x y
      rw [put_sign]
      simp only [put, Function.extend_apply' _ _ _ hi]
      ring
    · simp only [put, Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hj]
      exact Restricted.const (fun x => sign (x i) * B i j * sign (x j))

end Rigidity
end QuadraticSigns
