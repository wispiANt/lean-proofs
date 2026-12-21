module

public import DebSokal.Monic.Eulerian
public import DebSokal.Reversed.Local

/-!
# Specialization to the Eulerian weights

The weights `1 + (u - 1) * (n + 1)` satisfy the regularity inequality for every real `u ≥
1`. Given the two weighted sign estimates and the transition certificates, restore the
unit row to obtain the shifted reversal.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Join Triangles

lemma regular_weight {t : ℝ} (ht : 0 ≤ t) : Regular (Peel.weight t) := by
  intro n
  unfold Peel.weight
  rw [Nat.cast_succ]
  refine ⟨le_add_of_nonneg_left (by positivity),?_,?_⟩ <;> linarith

lemma bounded_weight {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 8) : Bounded (Peel.weight t) := by
  intro n
  have h := regular_weight ht n
  refine ⟨h.1,h.2.1,?_⟩
  unfold Peel.weight
  rw [Nat.cast_succ]
  linarith

theorem lift_weight {u : ℝ} (hu : 1 ≤ u) (h : LocalFour (Peel.weight (u-1)))
    {n : ℕ} (hn : n ≤ 4) : Supported (Three.corrected u) n := by
  have e := Three.Gen.backward u
  rw [Three.Gen.reverse_table] at e
  exact restore (fun _ => rfl) e
    (fun _ hi => all_four (Peel.weight_pos (sub_nonneg.mpr hu)) h (hi.trans hn))

theorem bounded_order (h : Verified) {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 9)
    {n : ℕ} (hn : n ≤ 4) : Supported (Three.corrected u) n :=
  lift_weight hu (bounded_local h (bounded_weight (sub_nonneg.mpr hu) (by linarith))) hn

theorem unrestricted_order (h : Verified) (p : Ten) (q : Twenty) {u : ℝ} (hu : 1 ≤ u)
    {n : ℕ} (hn : n ≤ 4) : Supported (Three.corrected u) n :=
  lift_weight hu (regular_local h p q (regular_weight (sub_nonneg.mpr hu))) hn

end DebSokal.Four
