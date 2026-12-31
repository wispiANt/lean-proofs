module
public import AsymmetricCovering.Overlap
import Mathlib.Tactic.Ring

/-! Independence under a finite product weight, including cellwise restrictions. -/
@[expose] public section
namespace AsymmetricCovering.Cells
open Finset
noncomputable section
variable {B U : Type} [Fintype B] [DecidableEq B] [Fintype U]

def mass (p : B → U → ℝ) (x : B → U) := ∏ b, p b (x b)

theorem total (p : B → U → ℝ) :
    ∑ x, mass p x = ∏ b, ∑ u, p b u := (Fintype.prod_sum p).symm

def splice (S : Finset B) (x y : B → U) (b : B) := if b ∈ S then x b else y b

def exchange (S : Finset B) : Equiv.Perm ((B → U) × (B → U)) where
  toFun z := (splice S z.2 z.1,splice S z.1 z.2)
  invFun z := (splice S z.2 z.1,splice S z.1 z.2)
  left_inv z := by ext b <;> by_cases hb : b ∈ S <;> simp [splice,hb]
  right_inv z := by ext b <;> by_cases hb : b ∈ S <;> simp [splice,hb]

def Local (S : Finset B) (X : (B → U) → ℝ) :=
  ∀ x y, (∀ b ∈ S, x b = y b) → X x = X y

theorem independent (p : B → U → ℝ) (S T : Finset B) (X Y : (B → U) → ℝ)
    (hx : Local S X) (hy : Local T Y) (hd : Disjoint S T) :
    (∑ x, mass p x) * (∑ y, mass p y * (X y * Y y)) =
      (∑ x, mass p x * X x) * (∑ y, mass p y * Y y) := by
  let g := fun z : (B → U) × (B → U) => (mass p z.1 * X z.1) * (mass p z.2 * Y z.2)
  have he (x y : B → U) :
      mass p x * (mass p y * (X y * Y y)) = g (exchange S (x,y)) := by
    have hp : mass p (splice S y x) * mass p (splice S x y) = mass p x * mass p y := by
      unfold mass
      rw [← prod_mul_distrib,← prod_mul_distrib]
      apply prod_congr rfl
      intro b _
      by_cases hb : b ∈ S <;> simp [splice,hb,mul_comm]
    have h1 : X (splice S y x) = X y := hx _ _ fun b hb => ite_eq_left hb
    have h2 : Y (splice S x y) = Y y :=
      hy _ _ fun b hb => ite_eq_right (fun h => disjoint_left.mp hd h hb)
    change _ = (mass p (splice S y x) * X (splice S y x)) *
      (mass p (splice S x y) * Y (splice S x y))
    rw [h1,h2,mul_mul_mul_comm,hp,mul_assoc]
  have h := Equiv.sum_comp (exchange S) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp_rw [← he] at h
  rw [sum_mul,sum_mul]
  simp only [mul_sum]
  exact h

theorem zero_covariance (p : B → U → ℝ) (hp : ∀ b u, 0 ≤ p b u)
    (S T : Finset B) (X Y : (B → U) → ℝ)
    (hx : Local S X) (hy : Local T Y) (hd : Disjoint S T) (u v : ℝ)
    (mx : ∑ z, mass p z * X z = (∑ z, mass p z)*u)
    (my : ∑ z, mass p z * Y z = (∑ z, mass p z)*v) :
    ∑ z, mass p z * ((X z - u)*(Y z - v)) = 0 := by
  have hn (x : B → U) : 0 ≤ mass p x := prod_nonneg fun b _ => hp b _
  by_cases h0 : ∑ x, mass p x = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun x _ => hn x)).mp h0
    exact sum_eq_zero fun x h => by rw [hz x h,zero_mul]
  apply centered_pair _ _ _ _ _ mx my
  apply mul_left_cancel₀ h0
  rw [independent p S T X Y hx hy hd,mx,my]
  ring

theorem local_variance {I : Type} [DecidableEq I]
    (p : B → U → ℝ) (hp : ∀ b u, 0 ≤ p b u) (hs : ∑ z, mass p z ≤ 1)
    (S : Finset I) (X : (B → U) → I → ℝ) (μ : I → ℝ)
    (hx : ∀ z i, i ∈ S → X z i ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i ∈ S, μ i ∈ Set.Icc (0:ℝ) 1)
    (read : I → Finset B) (r d : ℕ) (hr : ∀ i ∈ S, (read i).card ≤ r)
    (hd : ∀ b, (S.filter fun j => b ∈ read j).card ≤ d)
    (hl : ∀ i ∈ S, Local (read i) (fun z => X z i))
    (mean : ∀ i ∈ S, ∑ z, mass p z * X z i = (∑ z, mass p z)*μ i)
    (deg : (B → U) → ℝ) (D err : ℝ)
    (he : ∀ z, 0 < mass p z → |(deg z - D) - ∑ i ∈ S, (X z i - μ i)| ≤ err) :
    ∑ z, mass p z * (deg z - D)^2 ≤ 2*(S.card*((r:ℝ)*d) + err^2) := by
  refine degree_variance _ (fun _ => prod_nonneg fun b _ => hp b _) hs S X μ hx hm
    (fun i => S.filter fun j => ¬ Disjoint (read i) (read j)) _ ?_ ?_ _ _ _ he
  · intro i hi
    exact_mod_cast test_overlap S read r d hr hd i hi
  · intro i hi j hj hn
    have h : Disjoint (read i) (read j) := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj,h⟩)
    exact zero_covariance p hp _ _ _ _ (hl i hi) (hl j hj) h _ _ (mean i hi) (mean j hj)

end
end AsymmetricCovering.Cells
