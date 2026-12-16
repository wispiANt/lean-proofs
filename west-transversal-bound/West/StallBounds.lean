module
public import West.Weight
import Mathlib.Tactic.Linarith

public section
namespace Papers.arxiv_2606_16921.Stall
variable {h l : ℕ} {b U : ℝ}

lemma outside (hr : 2 ≤ h + l) (hc : 0 < h → 3 ≤ h + l)
    (hu : U ≤ l * b) (hb : b ≤ 1)
    (hp : h + 2 * (l : ℝ) - 1 < 3 * U)
    (hq : h + 2 * (l : ℝ) - 1 < 9 - 6 * b)
    (hz : h = 0 → h + 2 * (l : ℝ) - 4 < 2 * U - 4 * b) :
    h = 1 ∧ l = 2 ∧ b < 1 := by
  by_cases hh : h = 0
  · have hl : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
    specialize hz hh
    nlinarith
  have ha : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have ht : (3 : ℝ) ≤ h + (l : ℝ) := by exact_mod_cast hc (by omega)
  have hl : (2 : ℝ) ≤ l := by
    by_contra! hlt
    have hl1 : (l : ℝ) ≤ 1 := by
      have : l < 2 := by exact_mod_cast hlt
      exact_mod_cast (show l ≤ 1 by omega)
    nlinarith [(Nat.cast_nonneg (α := ℝ) l)]
  have hl3 : l < 3 := by
    by_contra! hn
    have hm : (3 : ℝ) ≤ l := by exact_mod_cast hn
    nlinarith [mul_lt_mul_of_pos_left hq (show (0 : ℝ) < l by linarith)]
  have hl2 : l = 2 := by
    have : 2 ≤ l := by exact_mod_cast hl
    omega
  subst l
  norm_num at hp hq hu ⊢
  have hh2 : (h : ℝ) < 2 := by linarith
  have : h < 2 := by exact_mod_cast hh2
  exact ⟨by omega, by linarith⟩

lemma single (hu : U ≤ l * b) (hb : b ≤ 1)
    (hp : h + 2 * (l : ℝ) - 2 < 2 * U - 2 * b)
    (hz : l = 0 → (h : ℝ) + 1 < b) : False := by
  by_cases hl : l = 0
  · linarith [hz hl, Nat.cast_nonneg (α := ℝ) h]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

lemma large (hh : 1 ≤ h) (hr : 2 ≤ h + l) (hc : 2 ≤ h → 3 ≤ h + l)
    (hu : U ≤ l * b) (hb : b ≤ 1) (hb0 : 0 ≤ b)
    (hp : h + 2 * (l : ℝ) + 2 < 9 / 2 - b + 4 * U)
    (hq : h + 2 * (l : ℝ) + 2 < 9 - 4 * b + U)
    (hs : l = 1 → h + 2 * (l : ℝ) - 4 < 2 * U - 2 * b)
    (hd : l = 1 → b + U < 3 / 2)
    (ht : h = 1 → l = 1 → U = 1) :
    h = 1 ∧ l = 2 ∧ b < 1 := by
  have ha : (1 : ℝ) ≤ h := by exact_mod_cast hh
  by_cases hl : l = 0
  · have hm : (3 : ℝ) ≤ h := by
      specialize hc (by omega)
      exact_mod_cast (show 3 ≤ h by omega)
    subst l
    norm_num at hp hq hu ⊢
    linarith
  by_cases hl1 : l = 1
  · specialize hs hl1
    specialize hd hl1
    subst l
    norm_num at hp hq hu hd hs ⊢
    have : (h : ℝ) < 2 := by linarith
    have : h < 2 := by exact_mod_cast this
    have he : h = 1 := by omega
    simp [he] at ht
    linarith
  have hl3 : l < 3 := by
    by_contra! hn
    have hm : (3 : ℝ) ≤ l := by exact_mod_cast hn
    nlinarith
  have hl2 : l = 2 := by omega
  subst l
  norm_num at hp hq hu hd hs ⊢
  have hh2 : (h : ℝ) < 2 := by linarith
  have : h < 2 := by exact_mod_cast hh2
  exact ⟨by omega, by linarith⟩
end Papers.arxiv_2606_16921.Stall
