module

public import Joined.Recover.StarBadCut
public import Joined.Recover.StarTracking

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- Avoiding the greatest label of an increasing missing indicator does not
increase its mean. In the reversed labels the excluded point is the paper's
smallest real point. -/
theorem star_reserved_split {V : Finset ℕ} {y k : ℕ} {f : Finset ℕ → ℝ}
    (hy : y ∈ V) (hmax : ∀ x ∈ V.erase y, x < y)
    (hk : k+1 ≤ (V.erase y).card) (hinc : Inc V f) :
    avg (V.erase y) (k+1) f ≤ avg V (k+1) f ∧
    avg V (k+1) f ≤ avg (V.erase y) k (fun A => f (insert y A)) := by
  have hcard := card_le_card (erase_subset y V)
  have hs := avg_split hy (hk.trans hcard) f
  have hm := inc_last hmax (notMem_erase y V) (by rwa [insert_erase hy]) hk
  let q : ℝ := ((k : ℝ)+1)/V.card
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : 0 ≤ 1-q := by
    dsimp [q]
    have hv : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
    rw [sub_nonneg,div_le_one hv]
    exact_mod_cast hk.trans hcard
  change avg V (k+1) f = q * _ + (1-q) * _ at hs
  rw [hs]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hm hq]
  · nlinarith only [mul_le_mul_of_nonneg_left hm hq']

/-- The single-deletion case of §8. The available variance budget for each
test is proportional to its own mean. -/
theorem star_single_choice {V : Finset ℕ} {b d r m : ℕ}
    (hr : 2 ≤ r) (hd : 0 < d) (hsize : r*d ≤ V.card) (hb : b ≤ d)
    (G : Finset ℕ → Prop) (a : Fin m → ℕ) (ha : ∀ j, a j ≤ d)
    (F : Fin m → Finset ℕ → ℝ) (h0 : ∀ j A, 0 ≤ F j A) (h1 : ∀ j A, F j A ≤ 1)
    (t : Fin m → ℝ) (ht : ∀ j, 0 < t j) (γ : ℝ)
    (hγ : γ ≤ avg V b (passRow G))
    (hbudget : ∑ j, avg V (a j) (F j) / ((r : ℝ)-1)^2 / (t j)^2 < γ) :
    ∃ B ⊆ V, B.card = b ∧ G B ∧
      ∀ j, |avg (V \ B) (a j) (F j) - avg V (a j) (F j)| ≤ t j := by
  have hD : d ≤ V.card := (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hsize
  have hbV := hb.trans hD
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < ((r : ℝ)-1)^2 := sq_pos_of_pos (by linarith)
  rw [avg_passRow_compl hbV] at hγ
  refine star_select_tracked hbV G
    (fun j B => avg (V \ B) (a j) (F j) - avg V (a j) (F j)) t ht
    (fun j => avg V (a j) (F j) / ((r : ℝ)-1)^2) ?_ (by linarith)
  intro j
  rw [le_div_iff₀ hp, mul_comm]
  exact star_removal_variance hr hd hsize (ha j) hb (h0 j) (h1 j)

end Window.Recover
