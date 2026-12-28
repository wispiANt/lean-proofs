module

public import Joined.MatchingMassPhaseBound

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The actual conditional characteristic function of one part's
linear increment under the canonical randomized matching. -/
noncomputable def matchingLinearPhase {n k : ℕ} (c : Fin n → ℝ) (S : ℝ)
    (π : Equiv.Perm (Fin n)) (X : SlicePoint n k) : ℂ :=
  ((matchingNoiseOutcomes (1/(((4 : ℕ) : ℝ)*S^2)) ((consecutiveMatching n π).map (fun e =>
    relabelSlice (n := n) (k := k) (Equiv.swap e.val.1 e.val.2)))).map
      (fun y => (y.2 : ℂ)*roundingPhase (score c (y.1 X).val-score c X.val))).sum

/-- Factoring the independent swaps on the two parts gives the
conditional phase of the sum of the two linear increments. -/
theorem matching_joint_phase_product {n m k l : ℕ} (c : Fin n → ℝ) (d : Fin m → ℝ)
    (S : ℝ) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m))
    (X : SlicePoint n k) (Y : SlicePoint m l) :
    let L := matchingNoiseOutcomes (1/(((4 : ℕ) : ℝ)*S^2)) ((consecutiveMatching n π).map (fun e =>
      relabelSlice (n := n) (k := k) (Equiv.swap e.val.1 e.val.2)))
    let R := matchingNoiseOutcomes (1/(((4 : ℕ) : ℝ)*S^2)) ((consecutiveMatching m σ).map (fun e =>
      relabelSlice (n := m) (k := l) (Equiv.swap e.val.1 e.val.2)))
    (L.map (fun x => (R.map (fun y => ((x.2*y.2 : ℝ) : ℂ)*
      roundingPhase ((score c (x.1 X).val-score c X.val)+(score d (y.1 Y).val-score d Y.val)))).sum)).sum =
      matchingLinearPhase c S π X*matchingLinearPhase d S σ Y := by
  intro L R
  have hPhase (s t : ℝ) : roundingPhase (s+t) = roundingPhase s*roundingPhase t := by
    unfold roundingPhase
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  let f (x : Equiv.Perm (SlicePoint n k) × ℝ) := (x.2 : ℂ)*
    roundingPhase (score c (x.1 X).val-score c X.val)
  let g (y : Equiv.Perm (SlicePoint m l) × ℝ) := (y.2 : ℂ)*
    roundingPhase (score d (y.1 Y).val-score d Y.val)
  let F (x : Equiv.Perm (SlicePoint n k) × ℝ) (y : Equiv.Perm (SlicePoint m l) × ℝ) :=
    ((x.2*y.2 : ℝ) : ℂ)*
      roundingPhase ((score c (x.1 X).val-score c X.val)+(score d (y.1 Y).val-score d Y.val))
  have hFG : ∀ x y, F x y = f x*g y := by
    intro x y
    simp only [F,f,g,Complex.ofReal_mul,hPhase]
    ring
  change (L.map (fun x => (R.map (F x)).sum)).sum = (L.map f).sum*(R.map g).sum
  have hFG' (x) : F x = fun y => f x*g y := funext (hFG x)
  simp only [hFG']
  have hMul (v : ℂ) (T : List (Equiv.Perm (SlicePoint m l) × ℝ)) :
      (T.map (fun y => v*g y)).sum = v*(T.map g).sum := by
    induction T with
    | nil => simp
    | cons y T ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  simp only [hMul]
  generalize hL : L = P
  clear hL
  induction P with
  | nil => simp
  | cons x P ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]

/-- The full conditional phase contracts by the active mass of each
part, since the other part's phase has modulus at most one. -/
theorem matching_joint_phase_contraction {n m k l : ℕ} (c : Fin n → ℝ) (d : Fin m → ℝ)
    (S : ℝ) (hS : 1 ≤ S) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m))
    (X : SlicePoint n k) (Y : SlicePoint m l) :
    ‖matchingLinearPhase c S π X*matchingLinearPhase d S σ Y‖ ≤
      Real.exp (-matchingActiveMass c S π X.val) ∧
    ‖matchingLinearPhase c S π X*matchingLinearPhase d S σ Y‖ ≤
      Real.exp (-matchingActiveMass d S σ Y.val) := by
  have hC : ‖matchingLinearPhase c S π X‖ ≤ Real.exp (-matchingActiveMass c S π X.val) :=
    matching_active_mass_phase_bound c S hS π X
  have hD : ‖matchingLinearPhase d S σ Y‖ ≤ Real.exp (-matchingActiveMass d S σ Y.val) :=
    matching_active_mass_phase_bound d S hS σ Y
  have hW {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (X : Row n) :
      0 ≤ matchingActiveMass c S π X := by
    unfold matchingActiveMass
    exact sum_nonneg fun _ _ => by dsimp only; split_ifs <;> simp [matchingPairWeight] <;> positivity
  rw [norm_mul]
  exact ⟨(mul_le_of_le_one_right (norm_nonneg _) (hD.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hW d σ Y.val))))).trans hC,
    (mul_le_of_le_one_left (norm_nonneg _) (hC.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hW c π X.val))))).trans hD⟩

end WindowRanks
