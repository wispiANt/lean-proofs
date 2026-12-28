module

public import Joined.LowDensities
public import Joined.Recover.StarTracking

@[expose] public section

open Finset LastStretch LastTools

namespace Window.Recover

open Classical in
noncomputable def passRow (G : Finset ℕ → Prop) (A : Finset ℕ) : ℝ :=
  if G A then 1 else 0

theorem passRow_compl (G : Finset ℕ → Prop) (A : Finset ℕ) :
    passRow G A = 1 - ms (fun _ : Unit => G) () A := by
  classical
  by_cases h : G A <;> simp [h, passRow, ms]

theorem avg_passRow_compl {V : Finset ℕ} {a : ℕ} (ha : a ≤ V.card) (G : Finset ℕ → Prop) :
    avg V a (passRow G) = 1 - avg V a (ms (fun _ : Unit => G) ()) := by
  change avg V a (fun A => passRow G A) = _
  simp_rw [passRow_compl]
  rw [avg_sub, avg_const ha]

private theorem smean_eq_avg (V : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℝ) :
    smean V k f = avg V k f := by rw [smean_eq, avg]

/-- Conditioning on membership of one label is precisely the average over its
link, with one fewer point in the erased population. -/
theorem selectedMean_link {V : Finset ℕ} {x a : ℕ}
    (hx : x ∈ V) (ha : a+1 ≤ V.card) (f : Finset ℕ → ℝ) :
    WindowSlices.selectedMean V (a+1) f x =
      avg (V.erase x) a (fun X => f (insert x X)) := by
  unfold WindowSlices.selectedMean
  rw [smean_eq_avg, avg_split hx ha]
  have hthrough : (avg (V.erase x) a fun A => if x ∈ insert x A then f (insert x A) else 0) =
      avg (V.erase x) a (fun A => f (insert x A)) := by
    apply avg_congr
    intro A _ _
    simp
  have haway : (avg (V.erase x) (a+1) fun A => if x ∈ A then f A else 0) = 0 := by
    calc
      _ = avg (V.erase x) (a+1) (fun _ => 0) :=
        avg_congr fun A hA _ => ite_eq_right (fun hm => (notMem_erase x V) (hA hm))
      _ = 0 := by unfold avg; simp
  rw [hthrough, haway]
  push_cast
  have hp : (0 : ℝ) < ((a : ℝ) + 1) / V.card := by
    have hV : 0 < V.card := by omega
    positivity
  simp only [mul_zero, add_zero]
  have hV' : (0 : ℝ) < V.card := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩)
  field_simp [hV'.ne']

set_option maxHeartbeats 600000 in
/-- Specialized version of §2.6 for the sparse branch of star recovery. -/
theorem star_low_link_drop {V : Finset ℕ} {k r : ℕ}
    (hr : 100 ≤ r) (hsize : (r : ℝ) * k / 4 ≤ V.card)
    (hk : 0 < k) (hkV : k ≤ V.card)
    (G : Finset ℕ → Prop) {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ x ∈ V, avg (V.erase x) (k-1) (fun A => passRow G (insert x A)) ≤ Δ) :
    let γ := avg V k (passRow G)
    avg V k (passRow (fun B => avg (V \ B) k (passRow G) <
      γ - 256 * Real.sqrt (Real.sqrt Δ) / r - 256 / (r : ℝ)^2)) ≤ γ / 8 := by
  classical
  let C := (V.powersetCard k).filter G
  let f (A : Finset ℕ) : ℝ := if A ∈ C then 1 else 0
  have hsame (X : Finset ℕ) (hX : X ⊆ V) (hXk : X.card = k) :
      f X = passRow G X := by
    by_cases h : G X <;> simp [f, C, hX, hXk, h, passRow]
  have hsmall : ∀ x ∈ V, WindowSlices.selectedMean V k f x ≤ Δ := by
    intro x hx
    have hk' : k-1+1=k := Nat.sub_add_cancel hk
    rw [← hk', selectedMean_link hx (by simpa only [hk'] using hkV)]
    refine (le_of_eq (avg_congr fun A hA hAk => ?_)).trans (hΔ x hx)
    apply hsame
    · exact insert_subset hx (hA.trans (erase_subset _ _))
    · rw [card_insert_of_notMem (fun hh => (notMem_erase _ _) (hA hh)), hAk, hk']
  have hfγ : smean V k f = avg V k (passRow G) := by
    rw [smean_eq_avg]
    exact avg_congr hsame
  have hh := WindowSlices.small_links hr hsize hkV C hΔ1 hsmall
  change sprob V k (fun B => Last.disMean V k f B <
      smean V k f - 256 * Real.sqrt (Real.sqrt Δ) / r - 256 / (r : ℝ)^2) ≤ smean V k f / 8 at hh
  rw [hfγ, sprob, smean_eq_avg] at hh
  refine (le_of_eq (avg_congr fun B _ _ => ?_)).trans hh
  have hB : Last.disMean V k f B = avg (V \ B) k (passRow G) := by
    unfold Last.disMean
    rw [card_powersetCard]
    exact avg_congr (fun A hA hAk => hsame A (hA.trans sdiff_subset) hAk)
  let P := avg (V \ B) k (passRow G) <
    avg V k (passRow G) - 256 * Real.sqrt (Real.sqrt Δ) / r - 256 / (r : ℝ)^2
  change passRow (fun _ => P) B = _
  rw [hB]
  by_cases h : P <;> simp [passRow, P, h]

end Window.Recover
