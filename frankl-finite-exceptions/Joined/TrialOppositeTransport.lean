module

public import Joined.TrialPairSymmetry
public import Joined.TrialRowTransport

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3000000

theorem trial_private_opposite_transport (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (n m a e l j k r : ℕ) (_hk : e = k+1) (_hlj : l+1 = j+m) (_he : 0 < e) (_hj : 0 < j)
    (_hsize : (↑(a+n : ℕ) : ℝ) + ↑(l+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (_hab : (↑(a+n : ℕ) : ℝ) ≤ 6 * ↑(l+1 : ℕ)) (_hba : (↑(l+1 : ℕ) : ℝ) ≤ 6 * a)
    (_hroom : a+n-1 + 2*(l+1) ≤ Fintype.card α)
    (_hsize₂ : (↑(r+m : ℕ) : ℝ) + ↑(k+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card β)
    (_hab₂ : (↑(r+m : ℕ) : ℝ) ≤ 6 * ↑(k+1 : ℕ))
    (_hba₂ : (↑(k+1 : ℕ) : ℝ) ≤ 6 * r)
    (_hroom₂ : r+m-1 + 2*(k+1) ≤ Fintype.card β)
    (_hout₂ : j+m+(a+n) ≤ Fintype.card α)
    (_hout : e+n+r ≤ Fintype.card β)
    (f : Finset α → Finset β → ℝ) (g : Finset β → Finset α → ℝ)
    (mask : Finset α → Finset β → Bool) (tag : Finset β → Finset α → Bool)
    (c : α → ℝ) (_hc : ∑ x : α, c x = 0) (d : β → ℝ) (_hd : ∑ y : β, d y = 0)
    (L R T U V : ℝ) (_hL : 0 ≤ L) (_hR : 0 ≤ R) (_hT : 0 ≤ T)
    (_hU : 0 ≤ U) (_hV : 0 ≤ V) (_hcL : ∀ x, |c x| ≤ L) (_hdL : ∀ y, |d y| ≤ L)
    (_hf : ∀ X ∈ powersetCard (a+n) univ, ∀ Y ∈ powersetCard e univ,
      |f X Y| ≤ if mask X Y then (1 : ℝ) else 0)
    (_hm : (𝔼 X ∈ powersetCard (a+n) univ, 𝔼 Y ∈ powersetCard e univ,
      if mask X Y then (1 : ℝ) else 0) ≤ min (R^2) (U^4))
    (_hg : ∀ X ∈ powersetCard (r+m) univ, ∀ Y ∈ powersetCard j univ,
      |g X Y| ≤ if tag X Y then (1 : ℝ) else 0)
    (_ht : (𝔼 X ∈ powersetCard (r+m) univ, 𝔼 Y ∈ powersetCard j univ,
      if tag X Y then (1 : ℝ) else 0) ≤ min (T^2) (V^4))
    (s : ℝ) (_hs : 1 ≤ s) (η : ℝ) (_hη : 0 < η)
    (_ha : (η*s)^2 ≤ a) (_hl : (η*s)^2 ≤ ↑(l+1 : ℕ))
    (_hdim : (η*s)^2 ≤ (Fintype.card β : ℝ) - ↑(e+n+r : ℕ))
    (_hr : (η*s)^2 ≤ r) (_he₂ : (η*s)^2 ≤ e)
    (_hdim₂ : (η*s)^2 ≤ (Fintype.card α : ℝ) - ↑(j+m+(a+n) : ℕ))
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
    let rev (Y : Finset α) (Z : Finset β) :=
      trialPrivateRowTest univ (List.replicate m true)
        (fun S => trialPrivateRowTest univ (List.replicate m false) (g S) Y) Z
    let δ : ℝ := if mixed then 1/s else 1
    |E a (l+1) (e+n) r (prior n f) rev - E (a+n) j e (r+m) f (fun Y Z => g Z Y)| ≤
      (n + (m : ℝ)) * (δ * ((8*L*H/η + 4*M*L^2 + 800*H/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V))) := by
  obtain ⟨H,h₀⟩ := trial_private_row_transport M decay
  refine ⟨H, ?_⟩
  intro weight v hw
  obtain ⟨hH,h⟩ := h₀ weight v hw
  refine ⟨hH, ?_⟩
  intro α β _ _ _ _ n m a e l j k r hk hlj he hj hsize hab hba hroom hsize₂ hab₂ hba₂
    hroom₂ hout₂ hout f g mask tag c hc d hd L R T U V hL hR hT hU hV hcL hdL hf hm hg ht
    s hs η hη ha hl hdim hr he₂ hdim₂ b w hw' u hu mixed Δ W score E prior rev δ
  have hg' (p : ℕ) (hp : p = 2 ∨ p = 4) :
      (𝔼 X ∈ powersetCard (l+1) univ, 𝔼 Y ∈ powersetCard r univ, rev X Y ^ p)
        ≤ min (T^2) (V^4) := by
    rw [hlj, expect_comm]
    exact (trial_path_moment m r j (by omega) (by omega) g tag hg p hp).trans ht
  have hf' (p : ℕ) (hp : p = 2 ∨ p = 4) :
      (𝔼 Y ∈ powersetCard (k+1) univ, 𝔼 X ∈ powersetCard (a+n) univ, f X Y ^ p)
        ≤ min (R^2) (U^4) := by
    rw [← hk, expect_comm]
    exact (trial_path_moment 0 (a+n) e (by omega) (by omega) f mask hf p hp).trans hm
  let cost := δ * ((8*L*H/η + 4*M*L^2 + 800*H/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V))
  have hpos := sq_pos_of_pos (mul_pos hη (by linarith : 0 < s))
  have hapos : 0 < a := by exact_mod_cast hpos.trans_le ha
  have first : |E a (l+1) (e+n) r (prior n f) rev -
      E (a+n) (l+1) e r f rev| ≤ n * cost :=
    h n a e l r he (by exact_mod_cast hpos.trans_le hr) hsize hab hba hroom hout f rev mask
      c hc d hd L R T U V hL hR hT hU hV hcL hdL hf hm
      ((hg' 2 (.inl rfl)).trans (min_le_left _ _))
      ((hg' 4 (.inr rfl)).trans (min_le_right _ _))
      s hs η hη ha hl hdim (fun P => score P.1 P.2 • w + b) u hu mixed
  have second := h m r j k (a+n) hj
    (by omega)
    hsize₂ hab₂ hba₂ hroom₂ hout₂ g (fun Y X => f X Y) tag d hd c hc L T R V U
    hL hT hR hV hU hdL hcL hg ht
    ((hf' 2 (.inl rfl)).trans (min_le_left _ _))
    ((hf' 4 (.inr rfl)).trans (min_le_right _ _))
    s hs η hη hr (by rw [← hk]; exact he₂) hdim₂
    (fun P => score P.2 P.1 • u + b) w hw' mixed
  have swap (i t : ℕ) (G : Finset α → Finset β → ℝ) :
      E (a+n) i e t f G =
        𝔼 Z ∈ powersetCard t (univ : Finset β), 𝔼 S ∈ powersetCard (k+1) (univ \ Z),
          𝔼 Y ∈ powersetCard i (univ : Finset α), 𝔼 X ∈ powersetCard (a+n) (univ \ Y),
            G Y Z * f X S * W ((((∑ z ∈ Z, d z) + ∑ y ∈ Y, c y) / s) • w +
              (score X S • u + b)) := by
    rw [← hk]
    let F := fun X Y S Z => f X S * G Y Z * W (score X S • u + (score Y Z • w + b))
    refine (trial_pair_order_symmetry (a+n) i e t F).1.trans ?_
    refine (trial_pair_order_symmetry i (a+n) t e (fun Y X Z S => F X Y S Z)).2.trans ?_
    refine expect_congr rfl fun Z _ => expect_congr rfl fun S _ =>
      expect_congr rfl fun Y _ => expect_congr rfl fun X _ => ?_
    unfold F
    rw [mul_comm (f X S), add_left_comm (score X S • u), add_comm (∑ z ∈ Z, d z)]
  rw [add_mul]
  refine (abs_sub_le _ (E (a+n) (l+1) e r f rev) _).trans (add_le_add first ?_)
  rw [swap, swap, hlj, mul_comm R T, mul_comm U V]
  exact second

end Window.Pairs
