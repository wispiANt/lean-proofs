module
public import AsymmetricCovering.StreamHistory
set_option synthInstance.maxSize 4096
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Cells
open scoped Classical
noncomputable section

theorem push {Ω B : Type} [Fintype Ω] [Fintype B] [DecidableEq B]
    (q : Ω → ℝ) (g : Ω → B) (μ : B → ℝ)
    (h : ∀ b, (∑ y, if g y = b then q y else 0) = μ b) (f : B → ℝ) :
    (∑ y, q y * f (g y)) = ∑ b, μ b * f b := by
  simp_rw [← h,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

variable {F I K U Ω : Type} [Field F] [DecidableEq I] [Fintype I]
  [Fintype Fˣ] [Fintype U] [Fintype K] [Fintype Ω]

def realize (x : First.Draw I K) (B : Exclusions F I K U) : Draw F I K U := (x.1,x.2,B)

theorem world_expect (p : Space I K → Bool → ℝ) (l : Bool → ℝ)
    (q : Ω → ℝ) (g : Ω → Exclusions F I K U) (t : I × K → Set (Fˣ × U) → ℝ)
    (h : ∀ b, (∑ y, if g y = b then q y else 0) = mass t b) (f : Draw F I K U → ℝ) :
    (∑ x, First.law p l x * ∑ y, q y * f (realize x (g y))) =
      ∑ z, world p t l z * f z := by
  have he (x) := push q g (mass t) h (fun b => f (realize x b))
  simp_rw [he]
  simp only [Fintype.sum_prod_type,world,First.law,realize,mul_assoc,mul_sum]

theorem atom {X V : Type} [Fintype X] [Fintype V] [DecidableEq X]
    (p : X → V → ℝ) (hp : ∀ x, ∑ v, p x v = 1) (x : X) (S : V → Prop) :
    prob p (fun a => S (a x)) = ∑ v, if S v then p x v else 0 := by
  simpa using
    cylinder p hp {x} (fun _ => S) (∑ v, if S v then p x v else 0)
      (fun b hb => by rw [mem_singleton.mp hb])

theorem mark_pair (p : ℝ) (l : Bool → ℝ) (hl : ∑ u, l u = 1)
    (i j : I) (z w : Space I K) (hne : (i,z) ≠ (j,w)) :
    (∑ x, First.law (fun _ => trial p) l x *
      if First.marks x i z ∧ First.marks x j w then (1:ℝ) else 0) = p^2 := by
  let P := fun _ : Space I K => trial p
  let R := fun _ : I => mass P
  let L := fun _ : I => mass (fun _ : Space I K => l)
  have hp : ∀ b, ∑ v, P b v = 1 := fun _ => trial_sum _
  have hR : ∀ b, ∑ v, R b v = 1 := fun _ => normalized P hp
  have hL : ∑ v, mass L v = 1 := normalized _ (fun _ => normalized _ (fun _ => hl))
  have h1 (b) : prob P (fun m => m b = true) = p := by
    rw [atom P hp b (fun u => u = true)]
    simp [P,trial]
  have h2 (b y) : prob R (fun m => m b y = true) = p := by
    rw [atom R hR b (fun m => m y = true)]
    exact h1 y
  have hM : prob R (fun m => m i z = true ∧ m j w = true) = p^2 := by
    by_cases he : i = j
    · subst j
      have hzw : z ≠ w := fun e => hne (congrArg (Prod.mk i) e)
      rw [atom R hR i (fun m => m z = true ∧ m w = true)]
      change prob P (fun m => m z = true ∧ m w = true) = _
      have hE (b) : event {b} (fun m : Space I K → Bool => m b = true) :=
        fun x y h => by dsimp only; rw [h _ (mem_singleton_self b)]
      rw [prob_and P hp (hE z) (hE w) (by simp [hzw]),h1,h1,sq]
    · have hE (b y) : event {b} (fun m : I → Space I K → Bool => m b y = true) :=
        fun x z h => by dsimp only; rw [h _ (mem_singleton_self b)]
      rw [prob_and R hR (hE i z) (hE j w) (by simp [he]),h2,h2,sq]
  rw [Fintype.sum_prod_type]
  trans (∑ v, mass L v) * prob R (fun m => m i z = true ∧ m j w = true)
  · rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [prob,mul_sum]
    exact sum_congr rfl fun m _ => by
      by_cases h : m i z = true ∧ m j w = true <;> simp only [First.law,First.marks,
        L,R,P,h,true_and,↓reduceIte,mul_one,mul_zero]
  · rw [hL,hM,one_mul]

end
end AsymmetricCovering.Stream
