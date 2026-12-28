module

public import Joined.RoundingFourier
public import Joined.SliceSwapNorm

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000

/-- Conditional complex phase in the actual experiment of independent
swap decisions. -/
noncomputable def matchingPhaseAverage {Ω : Type*} (p : ℝ) :
    List (Equiv.Perm Ω) → (Ω → ℂ) → Ω → ℂ
  | [], f => f
  | σ :: rest, f => fun x =>
    let g := matchingPhaseAverage p rest f
    ((1-p : ℝ) : ℂ)*g x+(p : ℂ)*g (σ x)

/-- The exponential phase associated with a real score increment. -/
noncomputable def roundingPhase (x : ℝ) : ℂ :=
  Complex.exp ((↑(((2 : ℕ) : ℝ)*Real.pi*x) : ℂ)*Complex.I)

private theorem phase_add (x y : ℝ) : roundingPhase (x+y) = roundingPhase x*roundingPhase y := by
  unfold roundingPhase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem matching_phase_mul {Ω : Type*} (p : ℝ) (xs : List (Equiv.Perm Ω))
    (a : ℂ) (f : Ω → ℂ) (x : Ω) :
    matchingPhaseAverage p xs (fun y => a*f y) x = a*matchingPhaseAverage p xs f x := by
  induction xs generalizing x with
  | nil => rfl
  | cons σ rest ih => simp only [matchingPhaseAverage,ih]; ring

/-- When different swaps leave each other's increments unchanged, the
conditional phase of their total increment is the product of the
individual phase factors at the unperturbed state. -/
theorem matching_phase_product {Ω : Type*} (p : ℝ) (xs : List (Equiv.Perm Ω)) (F : Ω → ℝ)
    (hInv : xs.Pairwise (fun σ τ => ∀ x, F (τ (σ x))-F (σ x) = F (τ x)-F x))
    (x : Ω) :
    matchingPhaseAverage p xs (fun y => roundingPhase (F y-F x)) x =
      (xs.map (fun σ => ((1-p : ℝ) : ℂ)+(p : ℂ)*roundingPhase (F (σ x)-F x))).prod := by
  induction xs generalizing x with
  | nil => simp [matchingPhaseAverage,roundingPhase]
  | cons σ rest ih =>
    obtain ⟨hHead,hRest⟩ := List.pairwise_cons.mp hInv
    simp only [matchingPhaseAverage,List.map_cons,List.prod_cons]
    rw [ih hRest x]
    have hShift : (fun y => roundingPhase (F y-F x)) =
        fun y => roundingPhase (F (σ x)-F x)*roundingPhase (F y-F (σ x)) := by
      funext y
      rw [← phase_add]
      congr 1
      ring
    rw [hShift,matching_phase_mul,ih hRest]
    have hFactors :
        (rest.map (fun τ => ((1-p : ℝ) : ℂ)+(p : ℂ)*roundingPhase (F (τ (σ x))-F (σ x)))).prod =
        (rest.map (fun τ => ((1-p : ℝ) : ℂ)+(p : ℂ)*roundingPhase (F (τ x)-F x))).prod := by
      apply congrArg List.prod
      exact List.map_congr_left (fun τ hτ => by rw [hHead τ hτ x])
    rw [hFactors]
    ring

/-- A single swap changes a linear score only at its two labels. -/
theorem swap_linear_score_difference {n : ℕ} (c : Fin n → ℝ) (X : Row n)
    (x y : Fin n) (hxy : x ≠ y) :
    score c (X.map (Equiv.swap x y).toEmbedding)-score c X =
      (c y-c x)*((if x ∈ X then (1 : ℝ) else 0)-(if y ∈ X then 1 else 0)) := by
  classical
  unfold score
  rw [sum_map,← sum_sub_distrib]
  have H (z : Fin n) :
      c (Equiv.swap x y z)-c z =
        (if z = x then c y-c x else 0)-(if z = y then c y-c x else 0) := by
    by_cases hx : z = x
    · subst z
      simp [hxy,Equiv.swap_apply_left]
    · by_cases hy : z = y
      · subst z
        simp only [hx,if_false,if_true,Equiv.swap_apply_right]
        ring
      · simp [hx,hy,Equiv.swap_apply_of_ne_of_ne hx hy]
  simp only [Equiv.toEmbedding_apply,H,sum_sub_distrib,sum_ite_eq']
  split_ifs <;> ring

/-- Independent, pairwise disjoint label swaps satisfy the phase
contraction on the actual linear score. -/
theorem matching_linear_phase_contraction {n k : ℕ} (c : Fin n → ℝ)
    (edges : List (DistinctLabelPair n)) (p : ℝ) (hp : p ∈ Set.Icc 0 (1/2 : ℝ))
    (hPairs : edges.Pairwise (fun e f => Disjoint
      ({e.val.1,e.val.2} : Row n) {f.val.1,f.val.2}))
    (X : SlicePoint n k) :
    let L := edges.map (fun e => relabelSlice (n := n) (k := k) (Equiv.swap e.val.1 e.val.2))
    ‖matchingPhaseAverage p L (fun Y : SlicePoint n k => roundingPhase
      (score c Y.val-score c X.val)) X‖ ≤
      Real.exp (-(4*p*((edges.map (fun e => integerDistanceSq
        ((c e.val.2-c e.val.1)*((if e.val.1 ∈ X.val then (1 : ℝ) else 0)-
          (if e.val.2 ∈ X.val then 1 else 0))))).sum))) := by
  classical
  intro L
  have hInv : L.Pairwise (fun σ τ => ∀ X : SlicePoint n k,
      score c (τ (σ X)).val-score c (σ X).val = score c (τ X).val-score c X.val) := by
    refine List.Pairwise.map _ (fun e f hef Y => ?_) hPairs
    change score c ((Y.val.map (Equiv.swap e.val.1 e.val.2).toEmbedding).map
      (Equiv.swap f.val.1 f.val.2).toEmbedding)-
      score c (Y.val.map (Equiv.swap e.val.1 e.val.2).toEmbedding) =
        score c (Y.val.map (Equiv.swap f.val.1 f.val.2).toEmbedding)-score c Y.val
    rw [swap_linear_score_difference c _ _ _ f.property,swap_linear_score_difference c _ _ _ f.property]
    have hUnchanged (z : Fin n) (hz : z ∈ ({f.val.1,f.val.2} : Row n)) :
        z ∈ Y.val.map (Equiv.swap e.val.1 e.val.2).toEmbedding ↔ z ∈ Y.val := by
      have hez : z ∉ ({e.val.1,e.val.2} : Row n) := fun h => disjoint_left.mp hef h hz
      obtain ⟨h₁,h₂⟩ : z ≠ e.val.1 ∧ z ≠ e.val.2 := by simpa only [mem_insert,mem_singleton,not_or] using hez
      rw [mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    simp only [hUnchanged _ (mem_insert_self _ _),hUnchanged _ (mem_insert_of_mem (mem_singleton_self _))]
  rw [matching_phase_product p L (fun X => score c X.val) hInv X]
  let d (e : DistinctLabelPair n) :=
    (c e.val.2-c e.val.1)*((if e.val.1 ∈ X.val then (1 : ℝ) else 0)-
      (if e.val.2 ∈ X.val then 1 else 0))
  have hD (e : DistinctLabelPair n) :
      score c ((relabelSlice (n := n) (k := k) (Equiv.swap e.val.1 e.val.2)) X).val-score c X.val =
        d e := swap_linear_score_difference c X.val e.val.1 e.val.2 e.property
  simp only [L,List.map_map,Function.comp_def,hD]
  clear hPairs hInv L
  induction edges with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,norm_mul]
    refine (mul_le_mul (bernoulli_phase_norm_le p (d e) hp) ih (norm_nonneg _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

end WindowRanks
