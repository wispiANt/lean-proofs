module
public import Critical.Mixture
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

variable {m B δ : ℝ}

theorem choose_cut (hr : 0 < r) (hm : 0 < m) (hb : 0 < B) (hd : 0 < δ)
    (hc : 0 < c) (hg : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < m/2 ∧ 2*r*ε < B ∧ 2*r*ε ≤ B*δ*(c*ε^γ) := by
  have h : 0 < 1-γ := sub_pos.mpr hg
  let a := B*δ*c/(2*r)
  have ha : 0 < a := by unfold a; positivity
  let ε := min (min (m/4) (B/(4*r))) (a^((1-γ)⁻¹))
  have he : 0 < ε := by unfold ε; positivity
  have u : ε ≤ m/4 := (min_le_left _ _).trans (min_le_left _ _)
  have v : ε ≤ B/(4*r) := (min_le_left _ _).trans (min_le_right _ _)
  have z := rpow_le_rpow he.le (show ε ≤ a^((1-γ)⁻¹) from min_le_right _ _) h.le
  rw [← rpow_mul ha.le,inv_mul_cancel₀ h.ne',rpow_one,rpow_sub he,rpow_one] at z
  have y := (le_div_iff₀ (by positivity : 0 < (2:ℝ)*r)).mp z
  rw [div_mul_eq_mul_div] at y
  refine ⟨ε,he,by linarith,by linarith [(le_div_iff₀ (by positivity)).mp v],?_⟩
  linarith only [(div_le_iff₀ (by positivity)).mp y]

theorem balance {L E F : ℝ} (hb : 0 < B) (hs : 0 < s) (he : 0 < ε)
    (h : 2*r*ε < B) (w : 2*r*ε ≤ B*δ*s) (hf : 0 ≤ F) (u : 0 ≤ E)
    (a : B*(L/ε) ≤ r*(F+E/s)) : 2*L ≤ F+δ*E := by
  have e := mul_le_mul_of_nonneg_right w (div_nonneg u hs.le)
  rw [mul_assoc (B*δ),mul_div_cancel₀ _ hs.ne'] at e
  apply le_of_mul_le_mul_left _ hb
  linarith only [e,mul_le_mul_of_nonneg_right h.le hf,
    (div_le_iff₀ he).mp (by rw [mul_div_assoc]; exact a : B*L/ε ≤ r*(F+E/s))]

theorem telescope {a b l e : Fin r → ℝ} (hm : 0 ≤ m) (ha : ∀ i, m ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i) (he : ∀ i, 0 ≤ e i)
    (hu : ∀ i, b i+l i ≤ 1) (hw : ∀ i, a i = b i+l i-e i) :
    (∏ i, a i) ≤ (∏ i, b i) + (∑ i, l i) - m^(r-1)*(∑ i, e i) := by
  have g := prod_gain hm ha (y := fun i => b i+l i) (fun i => by rw [hw]; exact sub_le_self _ (he i)) univ
  have f := prod_loss hb (y := fun i => b i+l i) (fun i => le_add_of_nonneg_right (hl i)) hu univ
  simp only [card_univ,Fintype.card_fin,show ∀ i, b i+l i-a i = e i by intro i; rw [hw,sub_sub_cancel]] at g
  simp only [add_sub_cancel_left] at f
  linarith
end Critical.Cert
