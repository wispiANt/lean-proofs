module

public import EK.LocalSpecCore

@[expose] public section


open Finset EMC EMC.Spec EMC.Cert
noncomputable section
namespace EK.LocalSpec

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

def z (k : ℕ) (G : Finset α → ℝ) := avg (layer k univ) G
def J (k : ℕ) (G : Finset α → ℝ) := dot (layer k univ) G (K k univ G)
def w (k : ℕ) (G : Finset α → ℝ) :=
  kap (Fintype.card α) k * ∑ i, coeff k G i ^ 2
def ω (k : ℕ) (G : Finset α → ℝ) := dot (layer k univ) (V k G) (V k G)
def gap (k : ℝ) := ρ k * (1 - t k)

theorem variance (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) :
    ω k G = z k G * (1-z k G) - w k G := by
  have hne : (layer k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  have hL := avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G)
  have hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w k G :=
    avg_lin_sq (by omega) (by omega) (sum_coeff k G)
  have h := ((van_V hk hn G).recover hne hL hw).2
  have hgg : dot (layer k univ) G G = z k G := by
    apply avg_congr
    intro X hx
    rcases hg X hx with e|e <;> simp [e]
  unfold ω V
  rw [residual_dot hne hL hw rfl rfl h h,hgg]
  unfold z
  ring

theorem K_V (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (G : Finset α → ℝ) (X : Finset α) (hX : X ∈ layer k univ) :
    K k univ (V k G) X = K k univ G X - z k G + ρ k * lin (coeff k G) X := by
  have hc : (univ \ X).card = 2*k+1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, (mem_powersetCard.mp hX).2]
    omega
  have h : k ≤ (univ \ X).card := by omega
  have he : k / ((univ \ X).card:ℝ) = ρ k := by rw [hc, ρ]; push_cast; rfl
  have hl : lin (coeff k G) (univ \ X) = -lin (coeff k G) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  unfold K V z
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h,
    he, hl, mul_neg, sub_neg_eq_add]

theorem residual_J (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (G : Finset α → ℝ) :
    dot (layer k univ) (K k univ (V k G)) (V k G) =
      J k G - z k G ^ 2 + ρ k * w k G := by
  have hv := (van_V hk hn G).applyK (l:=k) (by rw [card_univ]; omega)
  have hm := hv.mean (by decide)
  have hl := (hv.lin_mul (coeff k G)).mean (by decide)
  have hw : dot (layer k univ) G (lin (coeff k G)) = w k G := by
    simpa only [dot, w, sq] using avg_mul_lin (by omega : 0 < k) (by omega) G (sum_coeff k G)
  have he : dot (layer k univ) (K k univ (V k G)) (V k G) =
      dot (layer k univ) (K k univ (V k G)) G := by
    conv_lhs => rw [dot]; enter [2,X,2]; unfold V
    simp only [mul_sub,avg_sub,avg_mul_right,hl,hm,zero_mul,sub_zero]
    rfl
  rw [he,dot_congr (K_V hk hn G),add,sub,scale,comm _ (lin _),hw,comm _ (K k univ G)]
  simp only [dot,avg_mul_left,z,J,sq]

/-- Sharp lower spectral estimate on the orthogonal complement of linear functions. -/
theorem spectral (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) :
    (1 + ρ k) * z k G * (z k G - p₁ k) + gap k * ω k G ≤ J k G := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hρ : 0 < ρ k := by unfold ρ; positivity
  have h := (residual_bounds hk (by rw [card_univ,hn]) (van_V hk hn G)).2.1
  unfold T at h
  rw [scale, residual_J hk hn, neg_div, one_div, neg_mul, ← div_eq_inv_mul,
    neg_le, le_div_iff₀ hρ] at h
  have e : (1 + ρ k)*p₁ k = ρ k := by unfold ρ p₁; field_simp; ring
  unfold gap
  rw [← ω] at h
  linarith only [h, congrArg (fun x => x * z k G) e,
    congrArg (fun x => ρ k * x) (variance hk hn hg)]

end EK.LocalSpec
