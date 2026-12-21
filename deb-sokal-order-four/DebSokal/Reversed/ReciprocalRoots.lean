module

public import DebSokal.OrderThree.Minors

/-!
# Bounding the sum of reciprocal root magnitudes

The linear coefficient divided by the constant coefficient equals the sum of reciprocals
of the positive factor parameters. When earlier weights satisfy `s i ≥ 2 * i + 1`,
induction bounds this ratio by the row degree.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (seed row family)

lemma reciprocals (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    seed l 1 = (l.map (fun a => a⁻¹)).sum * seed l 0 := by
  induction l with
  | nil => norm_num [seed,Three.o]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have h := ih (fun _ he => hl _ (List.mem_cons_of_mem _ he))
    rw [List.map_cons,List.sum_cons,seed]
    simp only [Three.A,sub_self,Three.outside l _ (.inl (by decide : (0:ℤ)-1 < 0)),add_zero,h]
    field_simp
    ring

lemma ratio_bound {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (n : ℕ)
    (large : ∀ i, i < n → 2*(i:ℝ)+1 ≤ s i) :
    family s n 1 ≤ (n:ℝ) * family s n 0 := by
  induction n with
  | zero => simp [family]
  | succ n ih =>
    have a := hs n
    have b := Three.filled hs n 0 (Nat.zero_le _)
    have e := ih (fun i hi => large i (by omega))
    have p := mul_le_mul_of_nonneg_left e (show 0 ≤ s n+1 by positivity)
    have q := mul_le_mul_of_nonneg_right (large n (by omega)) b.le
    rw [family,family,Nat.cast_succ,Nat.cast_zero]
    linarith only [p,q]

theorem budget {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {n : ℕ} {l : List ℝ}
    (h : Three.Simple s n l) (large : ∀ i, i < n → 2*(i:ℝ)+1 ≤ s i) :
    (l.map (fun a => a⁻¹)).sum ≤ (l.length : ℝ) := by
  have t := reciprocals l h.2.1.all
  rw [Three.coeff h] at t
  change family s n 1 = _ * family s n 0 at t
  rw [h.1]
  apply le_of_mul_le_mul_right _ (Three.filled hs n 0 (Nat.zero_le _))
  rw [← t]
  exact ratio_bound hs n large

end DebSokal.Four
