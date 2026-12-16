module

public import EK.Shadow
public import EK.Basic

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Shadow

variable {k : ℕ} {F : Family k}

def factor (k : ℕ) : ℝ := (3*(k:ℝ)+2)/(2*k+2)

theorem K_nonneg (F : Family k) (Z : Finset (Point k)) :
    0 ≤ K k univ (ind F) Z := by
  unfold K avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro X _
  unfold ind
  split <;> norm_num

/-- Conditioning disjoint sampling on avoidance of one more point. -/
theorem condition (hk : 1 ≤ k) (F : Family k) {Z X : Finset (Point k)}
    (hz : Z ∈ layer (k-1) univ) (hx : X ∈ layer k univ) (hzx : Z ⊆ X) :
    K k univ (ind F) X ≤ factor k * K k univ (ind F) Z := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hx
  obtain ⟨ht, hd⟩ := mem_powersetCard.mp hz
  have ha : (layer k (univ \ X)).card = (3*k+1).choose k := by
    rw [layer, card_powersetCard, card_sdiff_of_subset hs, hc, card_univ, Fintype.card_fin]
    congr 1
    omega
  have hb : (layer k (univ \ Z)).card = (3*k+2).choose k := by
    rw [layer, card_powersetCard, card_sdiff_of_subset ht, hd, card_univ, Fintype.card_fin]
    congr 1
    omega
  have he : (((3*k+1).choose k : ℕ) : ℝ) * (3*k+2) =
      (((3*k+2).choose k : ℕ) : ℝ) * (2*k+2) := by
    have h := Nat.choose_mul_succ_eq (3*k+1) k
    rw [show 3*k+1+1-k = 2*k+2 by omega] at h
    exact_mod_cast h
  have hi : 0 < (((3*k+1).choose k : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : k ≤ 3*k+1)
  have hj : 0 < (((3*k+2).choose k : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : k ≤ 3*k+2)
  have hu : layer k (univ \ X) ⊆ layer k (univ \ Z) := by
    intro A hA
    obtain ⟨hu, hv⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨hu.trans (sdiff_subset_sdiff Subset.rfl hzx), hv⟩
  have hs' : ∑ A ∈ layer k (univ \ X), ind F A ≤ ∑ A ∈ layer k (univ \ Z), ind F A :=
    sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by unfold ind; split <;> norm_num)
  unfold K avg factor
  rw [ha, hb]
  refine (div_le_div_of_nonneg_right hs' hi.le).trans (le_of_eq ?_)
  field_simp
  linear_combination -(∑ A ∈ layer k (univ \ Z), ind F A) * he

/-- The transport inequality common to both choices of supersaturation
coefficient. Here E is the reciprocal of rho, and G is the coefficient of T. -/
theorem layer_transport (hk : 1 ≤ k) (hu : ∀ Z ∈ F, ∀ X, Z ⊆ X → X ∈ F)
    {r p E G : ℝ} (hr : 1 ≤ r) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hex : Expansion (layer (k-1) univ) (layer k univ) F r p)
    (T : Finset (Point k) → ℝ) (ht : ∀ X ∈ layer k univ, 0 ≤ T X)
    (hy : ∀ X ∈ layer k univ, 0 ≤ ind F X * (1 - E * K k univ (ind F) X) + G * T X)
    {m t e c : ℝ}
    (hm : avg (layer k univ) (fun X => ind F X * (1 - E * K k univ (ind F) X)) = m)
    (ht' : avg (layer k univ) T = t)
    (he : avg (layer (k-1) univ) (fun Z => ind F Z * K k univ (ind F) Z) = e)
    (hc : avg (layer (k-1) univ) (ind F) = c) :
    min (r*c) (c + (r-1)*p) ≤ m + G*t + r * factor k * E * e := by
  let w := fun Z => (factor k * E) * (ind F Z * K k univ (ind F) Z)
  have hw (Z) (_ : Z ∈ layer (k-1) univ) : 0 ≤ w Z :=
    mul_nonneg (mul_nonneg (by unfold factor; positivity) hE)
      (mul_nonneg (by unfold ind; split <;> norm_num) (K_nonneg _ _))
  have h := transport _ _ _ hr hex w _ hw hy (by
    intro Z hz hf X hx hzx
    unfold w
    rw [show ind F Z = 1 by simp [ind, hf], show ind F X = 1 by simp [ind, hu Z hf X hzx],
      one_mul, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (condition hk F hz hx hzx) hE,
      mul_nonneg hG (ht X hx)])
  unfold w at h
  rw [hc, avg_add, avg_mul_left, avg_mul_left, hm, ht', he] at h
  linarith only [h]

end EK.Shadow
