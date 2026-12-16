module

public import EK.ShadowExpansion
public import EK.Cap
public import EK.Counting

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Slope
open Counting EK.Finite

variable {k : ℕ} {F : Family k}

def J (F : Family k) (S : Block k) :=
  avg (layer k S) (fun Z => ind F Z * K k S (ind F) Z)

def T (F : Family k) (X : Block k) := ind F X * J F (univ \ X)

def Y (F : Family k) (X : Block k) :=
  ind F X * (1 - (E k : ℝ) * K k univ (ind F) X) +
    ((3 * gamma k / 5 : ℚ) : ℝ) * T F X

theorem T_nonneg (F : Family k) (X : Block k) : 0 ≤ T F X := by
  have h (Y : Block k) : 0 ≤ ind F Y := by unfold ind; split <;> norm_num
  apply mul_nonneg (h X)
  unfold J avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro Y _
  apply mul_nonneg (h Y)
  unfold K avg
  exact div_nonneg (sum_nonneg fun Z _ => h Z) (by positivity)

theorem avg_T (F : Family k) : avg (layer k univ) (T F) = three (tri F) := by
  unfold three T J K tri pair
  simp only [mul_assoc, avg_mul_left]

theorem avg_mass (F : Family k) :
    avg (layer k univ) (fun X => ind F X * (1 - (E k : ℝ) * K k univ (ind F) X)) =
      density F k - (E k : ℝ) * two k k (pair F) := by
  rw [density_avg]
  unfold two pair K
  simp only [mul_sub, mul_one, mul_left_comm _ ((E k : ℝ) : ℝ), avg_mul_left, avg_sub]

theorem mass_lower (hy : ∀ X ∈ layer k univ, 0 ≤ Y F X) :
    -((3 * gamma k / 5 : ℚ) : ℝ) * three (tri F) ≤
      density F k - (E k : ℝ) * two k k (pair F) := by
  have h : 0 ≤ avg (layer k univ) (Y F) :=
    div_nonneg (sum_nonneg hy) (by positivity)
  unfold Y at h
  rw [avg_add, avg_mul_left, avg_T, avg_mass] at h
  linarith only [h]

theorem flow (hk : 4 ≤ k) (hu : Up F) (hy : ∀ X ∈ layer k univ, 0 ≤ Y F X)
    (hc : density F (k-1) ≤ ((k:ℝ)-1)/(4*k+1)) :
    ∃ j : ℚ, (j = 1 ∨ j = lam k) ∧
      (lam k : ℝ) * (Cstar k : ℝ) + (j : ℝ)*(density F (k-1) - (Cstar k : ℝ)) ≤
      density F k - (E k : ℝ)*two k k (pair F) +
        ((3 * gamma k / 5 : ℚ) : ℝ)*three (tri F) + (EK.Finite.H k : ℝ)*two (k-1) k (pair F) := by
  have he : 1 ≤ E k := by
    have h : (4 : ℚ) ≤ k := by exact_mod_cast hk
    unfold E
    exact (one_le_div (by linarith : (0:ℚ) < k)).mpr (by linarith)
  have hg : 0 ≤ gamma k := mul_nonneg (by linarith : 0 ≤ E k) (sub_nonneg.mpr he)
  have h := Shadow.flow_bound hk hu (by exact_mod_cast (show 0 ≤ E k by linarith) : (0 : ℝ) ≤ E k)
    (by exact_mod_cast (show 0 ≤ 3 * gamma k / 5 by positivity) : (0 : ℝ) ≤ ((3 * gamma k / 5 : ℚ) : ℝ))
    (T F) (fun X _ => T_nonneg _ X) hy (avg_mass F) (avg_T F)
    (show avg (layer (k-1) univ) (fun Z => ind F Z * K k univ (ind F) Z) =
      two (k-1) k (pair F) by unfold two pair K; simp only [avg_mul_left])
    (density_avg _ _).symm hc
  have h₁ : (lam k : ℝ) = Shadow.rate k := by unfold lam Shadow.rate; push_cast; rfl
  have h₂ : (Cstar k : ℝ) = Shadow.pivot k := by unfold Cstar n Shadow.pivot; push_cast; rfl
  have h₃ : (EK.Finite.H k : ℝ) = Shadow.rate k * Shadow.factor k * (E k : ℝ) := by
    unfold EK.Finite.H Shadow.factor
    push_cast
    rw [h₁]
    ring
  split_ifs at h
  · exact ⟨1, Or.inl rfl, by rwa [h₁,h₂,h₃,Rat.cast_one]⟩
  exact ⟨lam k, Or.inr rfl, by rwa [h₁,h₂,h₃]⟩

end EK.Slope
