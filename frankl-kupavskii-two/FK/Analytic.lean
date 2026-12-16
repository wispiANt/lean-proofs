module

public import FK.SquareDefs
public import EMC.SpectralProj
public import EMC.SwapBounds

@[expose] public section

/-! Variable-density versions of the residual projection and covariance estimates,
adapted from EMC.SpectralProj, EMC.Spectral and EMC.SwapBounds. -/
open Finset EMC EMC.Spec FK.Cert
open EMC.Cert (ρ d t κ)
noncomputable section
namespace FK.Analytic
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
def residual (a : ℝ) (k : ℕ) (G : Finset α → ℝ) (X : Finset α) :=
  G X - a - lin (coeff k G) X

theorem van_rem {a : ℝ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) {G : Finset α → ℝ}
    (ha : avg (layer k univ) G = a) : Van univ k 2 (residual a k G) := by
  have hne : (layer k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  rcases Nat.eq_zero_or_pos B.card with h | h
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, residual, avg_sub, ha,
      avg_const hne, avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G), sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : B.card = 1)
  simpa only [dot, inc, residual, singleton_subset_iff, ha] using
    avg_residual_coord (by omega : 0 < k) (by omega) G i

theorem T_rem (a : ℝ) (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (G : Finset α → ℝ)
    (X : Finset α) (hX : X ∈ layer k univ) :
    T k univ (residual a k G) X = U k G X - c k a - lin (coeff k G) X := by
  have hc : (univ \ X).card = 2*k+1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, (mem_powersetCard.mp hX).2]
    omega
  have h : k ≤ (univ \ X).card := by omega
  have he : k / ((univ \ X).card:ℝ) = ρ k := by rw [hc, ρ]; push_cast; rfl
  have hl : lin (coeff k G) (univ \ X) = -lin (coeff k G) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hρ : 0 < ρ k := by unfold ρ; positivity
  unfold T K residual
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h, he, hl]
  change _ = 1 - avg (layer k (univ \ X)) G / ρ k - (1 - a / ρ k) - _
  field_simp
  ring


theorem projection {a : ℝ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {G : Finset α → ℝ} {w : ℝ} (hf : Van univ k 2 (residual a k G))
    (hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w) :
    avg (layer k univ) (fun X => (U k G X + d k * G X) * lin (coeff k G) X ^ 2) =
      (c k a + d k * a) * w + (1 + d k) * avg (layer k univ) (fun X => lin (coeff k G) X ^ 3) := by
  have hv := residual_quadratic hk (by rw [card_univ, hn]) hf
  let L := lin (coeff k G)
  have hz := ((hv.lin_mul (coeff k G)).lin_mul (coeff k G)).mean (by decide)
  have he :
      avg (layer k univ) (fun X => (U k G X + d k * G X) * (L X)^2 -
        (c k a + d k * a) * (L X)^2 - (1+d k) * (L X)^3) = 0 := by
    refine Eq.trans ?_ hz
    apply avg_congr
    intro X hX
    rw [T_rem a hk hn G X hX, residual]
    unfold L
    ring
  unfold L at he
  rw [avg_sub, avg_sub, avg_mul_left _ (c k a + d k * a), avg_mul_left _ (1+d k), hw] at he
  linarith

private theorem spectral_scalar {a : ℝ} {k : ℕ} (hk : 3 ≤ k) (m w u : ℝ)
    (h : -d k * (v k a - w) ≤ m - c k a * a - w ∧
      m - c k a * a - w ≤ t k * (v k a - w) ∧
      u - c k a * c k a - w ≤ (t k - d k) * (m - c k a * a - w) + d k * t k * (v k a - w)) :
    wLo k a m ≤ w ∧ w ≤ wHi k a m ∧ u ≤ B2 k a m w := by
  have hr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 < d k := div_pos (by linarith) (by positivity)
  have hd' : d k < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht : t k < 1 := by
    rw [t, div_lt_one (by linarith)]
    linarith [mul_lt_mul_of_pos_right hd' (by linarith : 0 < (k:ℝ)-2)]
  rw [wLo, wHi, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith), B2]
  exact ⟨by linarith only [h.2.1], by linarith only [h.1], by linarith only [h.2.2]⟩

/-- All spectral inputs from §2 and the vanishing quadratic component used in §5. -/
theorem spectral_bounds {a : ℝ} {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (G : Finset α → ℝ)
    (ha : avg (layer k univ) G = a) (hb : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1)
    (m w : ℝ) (hm : avg (layer k univ) (Y k G) = m)
    (hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w) :
    wLo k a m ≤ w ∧ w ≤ wHi k a m ∧ avg (layer k univ) (U k G) = c k a ∧
    avg (layer k univ) (fun X => G X * lin (coeff k G) X) = w ∧
    avg (layer k univ) (fun X => U k G X * lin (coeff k G) X) = w ∧
    avg (layer k univ) (fun X => U k G X ^ 2) ≤ B2 k a m w ∧
    avg (layer k univ) (fun X => (U k G X + d k * G X) * lin (coeff k G) X ^ 2) =
      (c k a + d k * a) * w + (1 + d k) * avg (layer k univ) (fun X => lin (coeff k G) X ^ 3) := by
  have hcard : (univ : Finset α).card = 3*k+1 := by rw [card_univ, hn]
  have hne : (layer k (univ : Finset α)).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hL := avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G)
  have hf := FK.Analytic.van_rem hk hn ha
  have hz := (hf.applyT hcard).congr (g := fun X => U k G X - c k a - lin (coeff k G) X)
    (T_rem a hk hn G)
  have hGL := (hf.recover hne hL hw).2
  obtain ⟨hU,hUL⟩ := hz.recover hne hL hw
  have hG2 : dot (layer k univ) G G = a := by
    refine Eq.trans ?_ ha
    exact avg_congr fun X hX => by rcases hb X hX with h | h <;> simp [h]
  have hUG : dot (layer k univ) (U k G) G = m := (Spec.comm _ _ _).trans hm
  have he (g : Finset α → ℝ) : dot (layer k univ) (T k univ (residual a k G)) g =
      dot (layer k univ) (fun X => U k G X - c k a - lin (coeff k G) X) g :=
    dot_congr (T_rem a hk hn G) g
  have h := residual_bounds hk hcard hf
  rw [he (residual a k G), he (T k univ (residual a k G)), Spec.comm _ _ (T k univ (residual a k G)), he] at h
  unfold residual at h
  rw [residual_dot hne hL hw ha ha hGL hGL, residual_dot hne hL hw hU ha hUL hGL,
    residual_dot hne hL hw hU hU hUL hUL, hG2, hUG,
    show a - a * a = v k a by unfold v; ring] at h
  obtain ⟨hl,hu,hb2⟩ := spectral_scalar hk m w _ h
  refine ⟨hl, hu, hU, hGL, hUL, ?_, FK.Analytic.projection hk hn hf hw⟩
  simpa only [sq, dot] using hb2


end FK.Analytic
namespace FK.Analytic
private theorem swap_scalar {a : ℝ} (ha : 0 < a) {x m z : ℝ} (hx : 0 < x)
    (h₁ : (3*x+1)/(3*x)*κ x*z*(ρ x*z) ≤
      (1-2*ρ x)*a + 2*ρ x*m - a*(1 - 2*a + ρ x*(a-m)))
    (h₂ : 0 ≤ 1 - 3*a + 3*ρ x*(a-m)) :
    mLo x a ≤ m ∧ m ≤ mHi x a ∧ κ x*z^2 ≤ B1 x a m := by
  have hr : 0 < ρ x := by unfold ρ; positivity
  have ht : 0 < (3*x+1)*ρ x/(3*x) := by positivity
  have hκ : 0 < κ x := by unfold κ; positivity
  have he : κ x*z^2 * ((3*x+1)*ρ x/(3*x)) ≤
      ρ x*(2+a)*m + (a)^2*(2-ρ x) - 2*ρ x*a := by
    calc
      _ = (3*x+1)/(3*x)*κ x*z*(ρ x*z) := by ring
      _ ≤ _ := h₁
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · rw [mLo, div_le_iff₀ (by positivity)]
    have h := (mul_nonneg (mul_nonneg hκ.le (sq_nonneg z)) ht.le).trans he
    linarith only [h]
  · rw [mHi, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [h₂]
  · rw [B1, ← inv_div, inv_mul_eq_div]
    exact (le_div_iff₀ ht).mpr he

variable {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ} {F : Finset (Finset α)}

/-- The two mean bounds and the first-coordinate bound follow together from
the signed swap for H, association, and the three-row statistics. -/
theorem swap_bounds {a : ℝ} (ha0 : 0 < a) (hk : 1 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hF : NoThree F) (hM : ShiftMono k (ind F))
    (ha : avg (layer k univ) (ind F) = a) (i : α) (hi : ∀ j, i ≤ j) :
    let m := avg (layer k univ) (Y k (ind F))
    mLo k a ≤ m ∧ m ≤ mHi k a ∧ κ k * coeff k (ind F) i ^ 2 ≤ B1 k a m := by
  have hl : k < Fintype.card α := by omega
  have hc := association hk hl hM (shiftMono_H hk hn hM) i
  have hx : 0 < (k:ℝ) := by exact_mod_cast hk
  have hi' := coeff_first_nonneg hk hl hM i hi
  have hb : ρ k * coeff k (ind F) i ≤ coeff k (H k (ind F)) i :=
    coeff_compare_first hk hl (fun _ _ h => delta_H_ge hk hn hF hM h) i hi
  have he : kap (Fintype.card α) k = κ k := by
    rw [kap, κ, hn]
    push_cast
    rw [show (3*(k:ℝ)+1)-k = 2*k+1 by ring, add_sub_cancel_right]
  obtain ⟨h₁,h₂,h₃⟩ := triple_stats hk hn hF
  rw [ha] at h₁ h₂ h₃
  rw [h₂, h₁, ha, he, hn] at hc
  push_cast at hc
  rw [add_sub_cancel_right] at hc
  apply swap_scalar ha0 hx _ h₃
  have hκ : 0 < κ k := by unfold κ; positivity
  exact le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) hc

end FK.Analytic
