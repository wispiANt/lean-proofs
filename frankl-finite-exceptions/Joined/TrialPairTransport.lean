module

public import Joined.TrialPairSymmetry
public import Joined.TrialRowTransport

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3000000

theorem trial_private_pair_transport (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (n m a e l j k : ℕ) (_hk : a+n = k+1) (_he : 0 < e) (_hj : 0 < j)
    (_hsize : (↑(a+n : ℕ) : ℝ) + ↑(l+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (_hab : (↑(a+n : ℕ) : ℝ) ≤ 6 * ↑(l+1 : ℕ)) (_hba : (↑(l+1 : ℕ) : ℝ) ≤ 6 * a)
    (_hroom : a+n-1 + 2*(l+1) ≤ Fintype.card α)
    (_hsize₂ : (↑(l+1+m : ℕ) : ℝ) + ↑(k+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (_hab₂ : (↑(l+1+m : ℕ) : ℝ) ≤ 6 * ↑(k+1 : ℕ))
    (_hba₂ : (↑(k+1 : ℕ) : ℝ) ≤ 6 * ↑(l+1 : ℕ))
    (_hroom₂ : l+1+m-1 + 2*(k+1) ≤ Fintype.card α)
    (_hout : e+n+(j+m) ≤ Fintype.card β)
    (f g : Finset α → Finset β → ℝ) (mask tag : Finset α → Finset β → Bool)
    (c : α → ℝ) (_hc : ∑ x : α, c x = 0) (d : β → ℝ) (_hd : ∑ y : β, d y = 0)
    (L R T U V : ℝ) (_hL : 0 ≤ L) (_hR : 0 ≤ R) (_hT : 0 ≤ T)
    (_hU : 0 ≤ U) (_hV : 0 ≤ V) (_hcL : ∀ x, |c x| ≤ L) (_hdL : ∀ y, |d y| ≤ L)
    (_hf : ∀ X ∈ powersetCard (a+n) univ, ∀ Y ∈ powersetCard e univ,
      |f X Y| ≤ if mask X Y then (1 : ℝ) else 0)
    (_hm : (𝔼 X ∈ powersetCard (a+n) univ, 𝔼 Y ∈ powersetCard e univ,
      if mask X Y then (1 : ℝ) else 0) ≤ min (R^2) (U^4))
    (_hg : ∀ X ∈ powersetCard (l+1+m) univ, ∀ Y ∈ powersetCard j univ,
      |g X Y| ≤ if tag X Y then (1 : ℝ) else 0)
    (_ht : (𝔼 X ∈ powersetCard (l+1+m) univ, 𝔼 Y ∈ powersetCard j univ,
      if tag X Y then (1 : ℝ) else 0) ≤ min (T^2) (V^4))
    (s : ℝ) (_hs : 1 ≤ s) (η : ℝ) (_hη : 0 < η)
    (_ha : (η*s)^2 ≤ a) (_hl : (η*s)^2 ≤ ↑(l+1 : ℕ))
    (_hdim : (η*s)^2 ≤ (Fintype.card β : ℝ) - ↑(e+n+(j+m) : ℕ))
    (b w : ℝ × ℝ) (_hw : ‖w‖ = 1) (u : ℝ × ℝ) (_hu : ‖u‖ = 1) (mixed : Bool),
    let Δ (w : ℝ × ℝ) := s * (weight w.1 w.2 - weight w.1 (w.2-1/s))
    let W (w : ℝ × ℝ) := if mixed then Δ w - Δ (w-(0,1/s)) else Δ w
    let score (X : Finset α) (Y : Finset β) :=
      ((∑ x ∈ X, c x) + ∑ y ∈ Y, d y) / s
    let E (i h t r : ℕ) (F G : Finset α → Finset β → ℝ) :=
      𝔼 X ∈ powersetCard i (univ : Finset α),
        𝔼 Y ∈ powersetCard h (univ \ X),
          𝔼 S ∈ powersetCard t (univ : Finset β),
            𝔼 T ∈ powersetCard r (univ \ S),
              F X S * G Y T * W (score X S • u + (score Y T • w + b))
    let prior (z : ℕ) (F : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β) :=
      trialPrivateRowTest univ (List.replicate z true)
        (fun S => trialPrivateRowTest univ (List.replicate z false) (F S) Y) X
    let δ : ℝ := if mixed then 1/s else 1
    |E a (l+1) (e+n) (j+m) (prior n f) (prior m g) - E (a+n) (l+1+m) e j f g| ≤
      (n + (m : ℝ)) * (δ * ((8*L*H/η + 4*M*L^2 + 800*H/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V))) := by
  obtain ⟨H,h₀⟩ := trial_private_row_transport M decay
  refine ⟨H, ?_⟩
  intro weight v hw
  obtain ⟨hH,h⟩ := h₀ weight v hw
  refine ⟨hH, ?_⟩
  intro α β _ _ _ _ n m a e l j k hk he hj hsize hab hba hroom hsize₂ hab₂ hba₂
    hroom₂ hout f g mask tag c hc d hd L R T U V hL hR hT hU hV hcL hdL hf hm hg ht
    s hs η hη ha hl hdim b w hw' u hu mixed Δ W score E prior δ
  have hg' (p : ℕ) (hp : p = 2 ∨ p = 4) :
      (𝔼 X ∈ powersetCard (l+1) univ, 𝔼 Y ∈ powersetCard (j+m) univ, prior m g X Y ^ p)
        ≤ min (T^2) (V^4) :=
    (trial_path_moment m (l+1) j (by omega) (by omega) g tag hg p hp).trans ht
  have hf' (p : ℕ) (hp : p = 2 ∨ p = 4) :
      (𝔼 X ∈ powersetCard (k+1) univ, 𝔼 Y ∈ powersetCard e univ, f X Y ^ p)
        ≤ min (R^2) (U^4) := by
    rw [← hk]
    exact (trial_path_moment 0 (a+n) e (by omega) (by omega) f mask hf p hp).trans hm
  let cost := δ * ((8*L*H/η + 4*M*L^2 + 800*H/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V))
  have first : |E a (l+1) (e+n) (j+m) (prior n f) (prior m g) -
      E (a+n) (l+1) e (j+m) f (prior m g)| ≤ n * cost :=
    h n a e l (j+m) he (by omega) hsize hab hba hroom hout f (prior m g) mask
      c hc d hd L R T U V hL hR hT hU hV hcL hdL hf hm
      ((hg' 2 (.inl rfl)).trans (min_le_left _ _))
      ((hg' 4 (.inr rfl)).trans (min_le_right _ _))
      s hs η hη ha hl hdim (fun P => score P.1 P.2 • w + b) u hu mixed
  have second := h m (l+1) j k e hj he hsize₂ hab₂ hba₂ hroom₂ (by omega)
    g f tag c hc d hd L T R V U hL hT hR hV hU hcL hdL hg ht
    ((hf' 2 (.inl rfl)).trans (min_le_left _ _))
    ((hf' 4 (.inr rfl)).trans (min_le_right _ _))
    s hs η hη hl (by rw [← hk]; exact ha.trans (by gcongr; omega))
    (hdim.trans (sub_le_sub_left (by exact_mod_cast (show j+m+e ≤ e+n+(j+m) by omega)) _))
    (fun P => score P.1 P.2 • u + b) w hw' mixed
  have swap (i t : ℕ) (G : Finset α → Finset β → ℝ) :
      E (a+n) i e t f G =
        𝔼 Y ∈ powersetCard i (univ : Finset α), 𝔼 X ∈ powersetCard (k+1) (univ \ Y),
          𝔼 Z ∈ powersetCard t (univ : Finset β), 𝔼 S ∈ powersetCard e (univ \ Z),
            G Y Z * f X S * W (score Y Z • w + (score X S • u + b)) := by
    rw [← hk]
    refine (trial_pair_order_symmetry (a+n) i e t (fun X Y S Z =>
      f X S * G Y Z * W (score X S • u + (score Y Z • w + b)))).1.trans ?_
    refine expect_congr rfl fun Y _ => expect_congr rfl fun X _ =>
      expect_congr rfl fun Z _ => expect_congr rfl fun S _ => ?_
    rw [mul_comm (f X S), add_left_comm (score X S • u)]
  rw [add_mul]
  refine (abs_sub_le _ (E (a+n) (l+1) e (j+m) f (prior m g)) _).trans
    (add_le_add first ?_)
  rw [swap, swap]
  rw [mul_comm R T, mul_comm U V]
  exact second

end Window.Pairs
