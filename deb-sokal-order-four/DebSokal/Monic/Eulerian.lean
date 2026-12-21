module

public import DebSokal.Recurrence.Restore
public import DebSokal.Monic.Rescaling

/-!
# Eulerian rows in the three-parameter table

With derivative multiplier one, place the Eulerian weight in the second parameter for
forward rows and in the intercept for reversed rows. Both identifications skip the initial
unit row.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Join

lemma forward (u : ℝ) (n j : ℕ) :
    Deb.E u (n+1) j = table (fun _ => 1) (Peel.weight (u-1)) (fun _ => 1) n j := by
  induction n generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ j => cases j <;> simp [Deb.E,table]
  | succ n ih =>
    cases j with
    | zero => rw [Deb.E,ih,table,one_mul]
    | succ j =>
      rw [Deb.E,ih,ih,table,Peel.weight,Nat.cast_succ]
      ring

lemma reverse_table (a : ℕ → ℝ) :
    table a (fun _ => 1) (fun _ => 1) = Three.family a := by
  funext n j
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rw [table,ih,Three.family]
    | succ j => rw [table,ih,ih,Three.family];ring

lemma backward (u : ℝ) (n j : ℕ) :
    Three.corrected u (n+1) j = table (Peel.weight (u-1)) (fun _ => 1) (fun _ => 1) n j := by
  rw [reverse_table,Three.specialize,Peel.source,sub_add_cancel]
  rfl

theorem both {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : n ≤ 3) :
    Supported (Deb.E u) n ∧ Supported (Three.corrected u) n := by
  have hs := sub_nonneg.mpr hu
  have hw := Peel.weight_pos hs
  constructor
  · apply restore (fun _ => rfl) (forward u)
    intro i hi r c hr hc
    apply constant_beta (fun _ => zero_lt_one) hw zero_lt_one _ (hi.trans hn) r c hr hc
    intro j
    unfold Peel.weight
    rw [Nat.cast_succ]
    linarith
  apply restore (fun _ => rfl) (backward u)
  intro i hi r c hr hc
  exact constant_beta hw (fun _ => zero_lt_one) zero_lt_one (fun _ => by norm_num)
    (hi.trans hn) r c hr hc

end DebSokal.Three.Gen
