module
public import AsymmetricCovering.SuffixTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coarse estimate for every suffix length, with an explicit constant.
The independent center construction is used only for this estimate. -/
@[expose] public section
namespace AsymmetricCovering

def threshold (R : ℕ) := 2 * (8*R + 4*2^(R+2) + budget R)

def suffixConstant (R : ℕ) := (threshold R)^R + 2*budget R

theorem D_le_all (n R : ℕ) : D n R ≤ 2^n := by
  simpa [Word] using minimum_le (full_cover n R)

theorem coarse_scaled (R n : ℕ) :
    (n:ℝ)^R * D n R ≤ (suffixConstant R : ℝ) * 2^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let C := (suffixConstant R : ℝ)
    have hc : 0 ≤ C := Nat.cast_nonneg _
    by_cases h : n ≤ threshold R ∨ R = 0
    · have hs : (n:ℝ)^R ≤ C := by
        unfold C suffixConstant
        push_cast
        apply le_add_of_le_of_nonneg _ (by positivity)
        rcases h with h|h
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) R
        · simp [h]
      exact mul_le_mul hs (by exact_mod_cast D_le_all n R) (Nat.cast_nonneg _) hc
    push Not at h
    let m := n/2
    let k := n-m
    have hN := h.1
    unfold threshold at hN
    have hmn : m+k = n := by unfold k m; omega
    have hnk : n ≤ 2*k := by unfold k m; omega
    have hnm : n ≤ 3*m := by unfold m; omega
    have hkm : k < n := by unfold k m; omega
    have hn : 0 < n := by omega
    have hb : (budget R:ℝ) ≤ (n:ℝ)^R := by
      exact_mod_cast (show budget R ≤ n by omega).trans (Nat.le_self_pow h.2 n)
    let p := (budget R:ℝ)/(n:ℝ)^R
    have hp : 0 ≤ p := by unfold p; positivity
    have hu : p ≤ 1 := (div_le_one (by positivity : (0:ℝ) < (n:ℝ)^R)).mpr hb
    have hpe : (n:ℝ)^R * p = budget R := mul_div_cancel₀ _ (by positivity)
    let S := ∑ x : Word m, (1-p)^((m - x.card).choose R)
    have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hu) _
    have hs' : S * 2^(R+1) ≤ (2:ℝ)^m := small_miss hnm (by unfold m; omega)
      (by unfold m; omega) p hp hu hpe hn
    have hi : (k:ℝ)^R * D k R ≤ C * 2^k := ih k hkm
    have hnh : (n:ℝ)^R ≤ 2^R * (k:ℝ)^R := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnk) _
    have hbad : 2 * ((n:ℝ)^R * (S * D k R)) ≤ C * 2^n := by
      calc
        _ ≤ 2 * ((2^R * (k:ℝ)^R) * (S * D k R)) := by gcongr
        _ = S * 2^(R+1) * ((k:ℝ)^R * D k R) := by ring
        _ ≤ 2^m * (C * 2^k) := mul_le_mul hs' hi (by positivity) (by positivity)
        _ = C * 2^n := by rw [← hmn,pow_add]; ring
    have hmain : 2 * ((n:ℝ)^R * (2^m * p * 2^k)) ≤ C * 2^n := by
      calc
        _ = 2 * ((n:ℝ)^R * p) * (2^m * 2^k) := by ring
        _ ≤ _ := by
          rw [hpe,← pow_add,hmn]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold C suffixConstant
          push_cast
          exact le_add_of_nonneg_left (by positivity)
    have hcost := random_repair m k R p hp hu
    rw [hmn] at hcost
    refine (mul_le_mul_of_nonneg_left hcost (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    change (n:ℝ)^R * (2^m * p * 2^k + S * D k R) ≤ C * 2^n
    rw [mul_add]
    linarith

theorem coarse_suffix (R : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (n:ℝ)^R * D n R / 2^n ≤ C := by
  refine ⟨(suffixConstant R:ℝ)+1, by positivity, fun n => ?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  exact (coarse_scaled R n).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))

end AsymmetricCovering
