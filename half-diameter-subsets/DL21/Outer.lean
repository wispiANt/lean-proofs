module

public import DL21.Polygon

@[expose] public section

noncomputable section
open Finset Real Metric
open scoped Classical
namespace DL21

def outer (m : ℕ) := (range m).image (vertex m)

lemma outer_norm {m : ℕ} {x : ℂ} (hx : x ∈ outer m) : ‖x‖ = 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact unit_vertex m i

lemma outer_card (m : ℕ) : (outer m).card = m := by
  have sep (i j : ℕ) (h : i < j) (hj : j < m) : vertex m i ≠ vertex m j := by
    apply dist_pos.mp
    rw [chord h.le hj]
    let d := min (j-i) (m-(j-i))
    have hd : 0 < d := by unfold d; omega
    have hd' : d < m := by unfold d; omega
    have hm : 0 < m := by omega
    have hπ := angle_strict hm hd'
    have he : angle m m = π := by
      unfold angle
      field_simp
    rw [he] at hπ
    exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi
      (show 0 < angle m d by unfold angle; positivity) hπ)
  unfold outer
  rw [card_image_of_injOn, card_range]
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (sep i j h (mem_range.mp hj) he).elim
  · exact h
  · exact (sep j i h (mem_range.mp hi) he.symm).elim

lemma long_chord {m k i j : ℕ} (hm : m+1 = 6*k) (hij : i ≤ j) (hj : j < m)
    (hk : k ≤ min (j-i) (m-(j-i))) : 1 < dist (vertex m i) (vertex m j) := by
  let d := min (j-i) (m-(j-i))
  have h : 2*d < m := by unfold d; omega
  have hd : (m : ℝ) < 6*d := by exact_mod_cast (show m < 6*d by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha : π/6 < angle m d := by
    unfold angle
    rw [lt_div_iff₀ hm']
    nlinarith [mul_lt_mul_of_pos_right hd pi_pos]
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (angle_half h).le ha
  rw [sin_pi_div_six] at hs
  rw [chord hij hj]
  change 1 < 2 * sin (angle m d)
  linarith

lemma outer_diam {m k : ℕ} (hm : m+1 = 6*k) :
    1 < diam (outer m : Set ℂ) ∧ diam (outer m : Set ℂ) < 2 := by
  let r := 3*k-1
  have hr : 2*r < m := by unfold r; omega
  have hrm : r < m := by omega
  have he : min (r-0) (m-(r-0)) = r := by omega
  have hp : 0 < m := by omega
  have h0 : vertex m 0 ∈ outer m := mem_image_of_mem _ (mem_range.mpr hp)
  have h1 : vertex m r ∈ outer m := mem_image_of_mem _ (mem_range.mpr hrm)
  have hl := long_chord hm (Nat.zero_le r) hrm (by unfold r; omega)
  have hub (i j : ℕ) (hij : i ≤ j) (hj : j < m) :
      dist (vertex m i) (vertex m j) ≤ dist (vertex m 0) (vertex m r) := by
    rw [chord hij hj, chord (Nat.zero_le r) hrm, he]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sin_le_sin_of_le_of_le_pi_div_two _ (angle_half hr).le
    · exact (angle_strict hp).monotone (by unfold r; omega)
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by unfold angle; positivity)
  constructor
  · exact hl.trans_le (dist_le_diam_of_mem (outer m).finite_toSet.isBounded h0 h1)
  have hd : diam (outer m : Set ℂ) ≤ dist (vertex m 0) (vertex m r) := by
    apply diam_le_of_forall_dist_le dist_nonneg
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ outer m from hx)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show y ∈ outer m from hy)
    rcases le_total i j with h | h
    · exact hub i j h (mem_range.mp hj)
    rw [dist_comm]
    exact hub j i h (mem_range.mp hi)
  apply hd.trans_lt
  rw [chord (Nat.zero_le r) hrm, he]
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two
    (le_trans (neg_nonpos.mpr (by positivity)) (by unfold angle; positivity)) le_rfl (angle_half hr)
  rw [sin_pi_div_two] at hs
  linarith

lemma outer_small {m k : ℕ} (hm : m+1 = 6*k) {Y : Finset ℂ}
    (hy : Y ⊆ outer m) (hd : diam (Y : Set ℂ) ≤ 1) : Y.card ≤ k := by
  obtain ⟨s,hs,rfl⟩ := subset_image_iff.mp hy
  apply card_image_le.trans
  apply span hm s hs
  intro i hi j hj hij
  by_contra! h
  exact (long_chord hm hij (mem_range.mp (hs hj)) h).not_ge
    ((dist_le_diam_of_mem (s.image (vertex m)).finite_toSet.isBounded
      (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)).trans hd)

end DL21
