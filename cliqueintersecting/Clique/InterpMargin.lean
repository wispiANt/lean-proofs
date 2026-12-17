module
public import Clique.Interp
@[expose] public section
noncomputable section
namespace Clique

lemma margin {k L a v : ℕ} (hl : 4096 ≤ L) (hk : k ≤ L) (ha : L^6 ≤ a) (hv : v ≤ 2*L) :
    (2:ℝ) / (L:ℝ)^5 + (v:ℝ)^2 / a + (2^L - 1) * (2*(k:ℝ)^2/a)^L ≤ 10 / (L:ℝ)^4 := by
  have h : (4096:ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 < (L:ℝ) := by linarith
  have ha' : (L:ℝ)^6 ≤ a := by exact_mod_cast ha
  have hk' : (k:ℝ) ≤ L := by exact_mod_cast hk
  have hv' : (v:ℝ) ≤ 2*L := by exact_mod_cast hv
  have h1 : (2:ℝ)/L^5 ≤ 2/(L:ℝ)^4 := by field_simp; linarith
  have h2 : (v:ℝ)^2/a ≤ 4/(L:ℝ)^4 := by
    calc
      _ ≤ (2*(L:ℝ))^2/L^6 := by gcongr
      _ = _ := by field_simp; ring
  have h3 : 2*(2*(k:ℝ)^2/a) ≤ 4/(L:ℝ)^4 := by
    calc
      _ ≤ 2*(2*(L:ℝ)^2/L^6) := by gcongr
      _ = _ := by field_simp; ring
  have h4 : 4/(L:ℝ)^4 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (show (4:ℝ) ≤ L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have h5 : (2^L - 1) * (2*(k:ℝ)^2/a)^L ≤ 4/(L:ℝ)^4 := by
    calc
      _ ≤ 2^L * (2*(k:ℝ)^2/a)^L := by gcongr; linarith
      _ = (2*(2*(k:ℝ)^2/a))^L := (mul_pow _ _ _).symm
      _ ≤ (4/(L:ℝ)^4)^L := by gcongr
      _ ≤ _ := pow_le_of_le_one (by positivity) h4 (by omega)
  exact (add_le_add (add_le_add h1 h2) h5).trans_eq (by ring)

lemma strict_margin {L : ℕ} (hl : 4096 ≤ L) : 4 * (L:ℝ) * (10 / (L:ℝ)^4) < 1 := by
  have h : (4096:ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 < (L:ℝ) := by linarith
  field_simp
  linarith [show (L:ℝ) ≤ (L:ℝ)^3 from le_self_pow₀ (by linarith) (by decide)]
end Clique
