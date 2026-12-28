module

public import Joined.WindowMerge.StartObservedComparison

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- An observation that sees at least two distinct letters. -/
def NonconstantObservation (ι : Type*) := {p : ι → Fin 3 // ∀ a, p ≠ (fun _ => a)}

instance {ι : Type*} [Finite ι] : Finite (NonconstantObservation ι) :=
  inferInstanceAs (Finite {p : ι → Fin 3 // ∀ a, p ≠ (fun _ => a)})

noncomputable instance {ι : Type*} [Finite ι] : Fintype (NonconstantObservation ι) :=
  Fintype.ofFinite _

noncomputable instance {ι : Type*} : DecidableEq (NonconstantObservation ι) := Classical.decEq _

def classifyObservation {ι : Type*} (p : ι → Fin 3) : Fin 3 ⊕ NonconstantObservation ι := by
  classical
  exact if h : ∃ a, p = fun _ => a then .inl h.choose
    else .inr ⟨p,fun a ha => h ⟨a,ha⟩⟩

theorem classify_constant_observation {ι : Type*} [Nonempty ι] (a : Fin 3) :
    classifyObservation (fun _ : ι => a) = .inl a := by
  unfold classifyObservation
  have h : ∃ b, (fun _ : ι => a) = fun _ => b := ⟨a,rfl⟩
  rw [dif_pos h]
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact congrArg Sum.inl (congrFun h.choose_spec i).symm

def readClassifiedObservation {ι : Type*} : Fin 3 ⊕ NonconstantObservation ι → ι → Fin 3
  | .inl a => fun _ => a
  | .inr p => p.val

theorem read_classified_observation {ι : Type*} (p : ι → Fin 3) :
    readClassifiedObservation (classifyObservation p) = p := by
  unfold classifyObservation
  split
  next h => exact h.choose_spec.symm
  next h => rfl

theorem classify_read_observation {ι : Type*} [Nonempty ι] (x : Fin 3 ⊕ NonconstantObservation ι) :
    classifyObservation (readClassifiedObservation x) = x := by
  cases x with
  | inl a => exact classify_constant_observation a
  | inr p =>
    change classifyObservation p.val = .inr p
    unfold classifyObservation
    rw [dif_neg (by rintro ⟨a,ha⟩; exact p.property a ha)]
    rfl

def observationClassification {ι : Type*} [Nonempty ι] :
    (ι → Fin 3) ≃ Fin 3 ⊕ NonconstantObservation ι where
  toFun := classifyObservation
  invFun := readClassifiedObservation
  left_inv := read_classified_observation
  right_inv := classify_read_observation

/-- The one-sided start estimate for finite observations of the actual
triple paths conditioned on their unordered labels and count. -/
theorem one_sided_path_start_bound {ι β : Type*}
    [Fintype ι] [Fintype β] [Nonempty ι] [Nonempty β]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (τ κ L R lo hi : ℝ)
    (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ) (hκ : 0 ≤ κ)
    (hL₀ : L ≤ 0) (hR₀ : 0 ≤ R) (he : 4*κ*τ*(R-L) ≤ 1/4096)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i))
    (f : RepeatedStates (Fin 3 ⊕ NonconstantObservation ι) n → ℝ)
    (g : RepeatedStates (Fin 3 ⊕ NonconstantObservation β) n → ℝ) :
    let J (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R hi classifyObservation classifyObservation
    let K (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R lo classifyObservation classifyObservation
    let μ (i : Fin n) (x : Fin 3 ⊕ NonconstantObservation ι) := ∑ y, K i x y
    let ν (i : Fin n) (y : Fin 3 ⊕ NonconstantObservation β) := ∑ x, K i x y
    |∑ a, ∑ b, (repeatedMatrix n J a b-repeatedMatrix n K a b)*f a*g b| ≤
      80*κ*τ*(hi-lo)*finiteMarginalL2 (repeatedWeight n μ) f*finiteMarginalL2 (repeatedWeight n ν) g := by
  exact one_sided_observed_product_bound n v t r τ κ L R lo hi classifyObservation classifyObservation
    classify_constant_observation classify_constant_observation
    hτ hv hκ hL₀ hR₀ he hL hlohi hR hLBO hRBO side hside f g

theorem one_sided_start_conditional_average {Ω : Type*} [Fintype Ω]
    (w A B error : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, |error x| ≤ C*A x*B x) :
    |∑ x, w x*error x| ≤ C*finiteMarginalL2 w A*finiteMarginalL2 w B := by
  let a (x : Ω) := Real.sqrt (w x)*A x
  let b (x : Ω) := Real.sqrt (w x)*B x
  have he (x : Ω) : w x*(C*A x*B x) = C*(a x*b x) := by
    dsimp only [a,b]
    linear_combination (-C*A x*B x)*Real.sq_sqrt (hw x)
  have hs : (∑ x, |w x*error x|) ≤ (∑ x, w x*(C*A x*B x)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul,abs_of_nonneg (hw x)]
    exact mul_le_mul_of_nonneg_left (h x) (hw x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_)
  simp only [he,← Finset.mul_sum]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  simpa only [a,b,finiteMarginalL2,mul_pow,Real.sq_sqrt (hw _)] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b

end
end WindowMerge
