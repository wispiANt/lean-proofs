module

public import Joined.Short.CutoffSlabTest
public import Joined.Short.SlabConclusion

@[expose] public section

/-! §28 from Lemma 28.1 on: a rounded linear cutoff gives a block. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- The conclusion of Lemma 28.1. -/
def RoundedCoefficients (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∑ x, (c i x - roundedCoeff (Split.pure (s.params i) (K i)).m (c i) x)^2 ≤
      ε * (s.params i).r * (S i)^2

set_option maxHeartbeats 1000000 in
/-- (28.1), uniformly over the ranks `|j| ≤ B S`. -/
theorem cutoff_close_slabScore (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : LinearCutoff s K S M L μ c) (hR : RoundedCoefficients s K S c)
    {η ζ B : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hB : 0 < B) :
    ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
      let b := Split.pure (s.params i) (K i)
      Feasible b j ∧ density (univ : Finset (ChainOrders b)) (fun o => ζ * S i ≤
        |(familyCutoff b (s.family i) (M i) (L i) o : ℝ) -
          slabScore (insideSlab b.m (c i)) (outsideSlab b.m (c i)) (s.params i).r
            ((chainOfOrders o).row j)|) ≤ η := by
  classical
  obtain ⟨C, hC, hsq⟩ := h.square
  let ε := η * ζ^2 / 48
  have hε : 0 < ε := by positivity
  let G := 4 * C + 2 * B * C / ε + B + 2
  have hG : 0 < G := by positivity
  have hG₁ : 4 * C ≤ G := by dsimp only [G]; linarith [show 0 ≤ 2 * B * C / ε by positivity]
  have hG₂ : 2 * B * C / ε ≤ G := by dsimp only [G]; linarith
  have hG₃ : B + 2 ≤ G := by dsimp only [G]; linarith [show 0 ≤ 2 * B * C / ε by positivity]
  filter_upwards [hS, h.centred, hsq, h.mean (ζ / 16) (by positivity), h.residual ε hε,
    hR (ε / 6) (by positivity), hP, hs.2.1.eventually_ge_atTop 1,
    slab_scales hs hc₁ hP hA hS hSH (τ := ζ / 16) (B := B) (G := G) (by positivity) hB
      (by linarith)] with i hS hcen hsq hmean hres hround hPi hr hsc j hj
  let b := Split.pure (s.params i) (K i)
  let r : ℝ := (s.params i).r
  let T := S i
  obtain ⟨hm₀, hN₀, hGK, hGg, hKm, hgN, hGm, hGN, hav⟩ := hsc
  change G * T^2 ≤ (b.K : ℝ) at hGK
  change G * T^2 ≤ (b.g : ℝ) at hGg
  change 2 * (b.K : ℝ) ≤ b.m at hKm
  change 4 * (b.g : ℝ) ≤ b.N at hgN
  change G * r * T^2 ≤ (b.m : ℝ) at hGm
  change G * r * T^2 ≤ (b.N : ℝ) at hGN
  change (0 : ℝ) < b.m at hm₀
  change (0 : ℝ) < b.N at hN₀
  change 1 ≤ T at hS
  change |(j : ℝ)| ≤ B * T at hj
  change ∑ x, (c i x)^2 ≤ C * r * T^2 at hsq
  have hT₀ : 0 < T := by linarith
  have hTT : T ≤ T^2 := by nlinarith
  have hr₀ : 0 < r := by change (0 : ℝ) < ((s.params i).r : ℝ); exact_mod_cast hr
  have hr₁ : 1 ≤ r := by change (1 : ℝ) ≤ ((s.params i).r : ℝ); exact_mod_cast hr
  have hBT : B * T + 2 ≤ G * T^2 := by
    have : (B + 2) * T^2 ≤ G * T^2 := mul_le_mul_of_nonneg_right hG₃ (sq_nonneg T)
    nlinarith
  obtain ⟨j₁, j₂⟩ := abs_le.mp hj
  have f₁ : (2 : ℤ) ≤ (b.K : ℤ) + j := by
    exact_mod_cast (show (2 : ℝ) ≤ (b.K : ℝ) + j by linarith)
  have f₂ : (b.K : ℤ) + j ≤ b.m := by
    exact_mod_cast (show (b.K : ℝ) + j ≤ b.m by linarith)
  have f₃ : (2 : ℤ) ≤ (b.g : ℤ) - j := by
    exact_mod_cast (show (2 : ℝ) ≤ (b.g : ℝ) - j by linarith)
  have f₄ : (b.g : ℤ) - j ≤ b.N := by
    exact_mod_cast (show (b.g : ℝ) - j ≤ b.N by linarith)
  have hfe : Feasible b j := ⟨by omega, f₂, by omega, f₄⟩
  refine ⟨hfe, ?_⟩
  have hK₀ : b.K ≤ b.m := by
    exact_mod_cast (show (b.K : ℝ) ≤ b.m by linarith [Nat.cast_nonneg (α := ℝ) b.K])
  have hg₀ : b.g ≤ b.N := by
    exact_mod_cast (show (b.g : ℝ) ≤ b.N by linarith [Nat.cast_nonneg (α := ℝ) b.g])
  let I := insideSlab b.m (c i)
  let O := outsideSlab b.m (c i)
  let u := (I.card : ℝ) / b.m
  let v := -((O.card : ℝ) / b.N)
  have hcard : (I.card : ℝ) + O.card ≤ G * r * T^2 := by
    refine (slab_card_le (c i)).trans ?_
    have : 4 * C * (r * T^2) ≤ G * (r * T^2) := mul_le_mul_of_nonneg_right hG₁ (by positivity)
    linarith
  obtain ⟨he, hes⟩ := centredError_facts (b := b) hPi.2.le (by exact_mod_cast hm₀)
    (by exact_mod_cast hN₀) hcen
  -- the ranks
  have hrG : r ≤ G * r * T^2 := by
    have h₁ : 1 ≤ G * T^2 := by
      have : 2 * T^2 ≤ G * T^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg T)
      nlinarith
    calc
      r = r * 1 := (mul_one r).symm
      _ ≤ r * (G * T^2) := mul_le_mul_of_nonneg_left h₁ hr₀.le
      _ = _ := by ring
  obtain ⟨_, _, w₁, w₂⟩ := hav r hr₀.le hrG (-(j : ℝ)) (by rwa [abs_neg])
  change r * ((b.K : ℝ) - -(j : ℝ)) / b.m ≤ 3 * (r / r) at w₁
  change r * ((b.g : ℝ) + -(j : ℝ)) / b.N ≤ 3 * (r / r) at w₂
  rw [div_self hr₀.ne', mul_one] at w₁ w₂
  have hρ₁ : ((b.K : ℝ) + j) / b.m ≤ 3 / r := by
    rw [le_div_iff₀ hr₀]
    refine le_trans (le_of_eq ?_) w₁; ring
  have hρ₂ : ((b.g : ℝ) - j) / b.N ≤ 3 / r := by
    rw [le_div_iff₀ hr₀]
    refine le_trans (le_of_eq ?_) w₂; ring
  have hZ := row_square (b := b) hPi.2.le he f₁ f₂ f₃ f₄ hρ₁ hρ₂
  have hZ' : 2 * (3 / r) * ∑ x, (centredError b.m (c i) u v x)^2 ≤ ε * T^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (hes.trans hround) (show 0 ≤ 2 * (3 / r) by positivity)
    refine h₁.trans (le_of_eq ?_)
    change 2 * (3 / r) * (ε / 6 * r * T^2) = _
    field_simp; ring
  have hρ' {D : ℝ} (hD : 0 < D) (hGD : G * r * T^2 ≤ D) : |(j : ℝ)| / D ≤ B / (G * r) := by
    rw [div_le_div_iff₀ hD (by positivity)]
    calc
      _ ≤ B * T * (G * r) := mul_le_mul_of_nonneg_right hj (by positivity)
      _ ≤ B * T^2 * (G * r) := by gcongr
      _ = B * (G * r * T^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGD hB.le
  have hY := row_change_square (b := b) hPi.2.le hcen (by omega) f₂ hK₀ (by omega) f₄ hg₀
    (hρ' hm₀ hGm) (hρ' hN₀ hGN)
  have hY' : 2 * (B / (G * r)) * ∑ x, (c i x)^2 ≤ ε * T^2 := by
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
    calc
      _ = 2 * B * C / G * T^2 := by field_simp
      _ ≤ ε * T^2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
        rw [div_le_iff₀ hG]
        rw [div_le_iff₀ hε] at hG₂
        linarith
  -- the constant
  obtain ⟨m₁, _⟩ := hav I.card (Nat.cast_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) O.card]) (-(j : ℝ)) (by rwa [abs_neg])
  obtain ⟨_, m₂, _⟩ := hav O.card (Nat.cast_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) I.card]) (-(j : ℝ)) (by rwa [abs_neg])
  change |(I.card : ℝ) * ((b.K : ℝ) - -(j : ℝ)) / b.m - I.card / r| ≤ ζ / 16 * T at m₁
  change |(O.card : ℝ) * ((b.g : ℝ) + -(j : ℝ)) / b.N - O.card / r| ≤ ζ / 16 * T at m₂
  change |μ i| ≤ ζ / 16 * T at hmean
  let m := μ i + (((I.card : ℝ) - O.card) / r - u * (b.K + j) - v * (b.g - j))
  have hm : |m| ≤ ζ * T / 4 := by
    have e : m = μ i - ((I.card : ℝ) * ((b.K : ℝ) - -(j : ℝ)) / b.m - I.card / r) +
        ((O.card : ℝ) * ((b.g : ℝ) + -(j : ℝ)) / b.N - O.card / r) := by
      dsimp only [m, u, v]; ring
    rw [e]
    have := abs_add_le (μ i - ((I.card : ℝ) * ((b.K : ℝ) - -(j : ℝ)) / b.m - I.card / r))
      ((O.card : ℝ) * ((b.g : ℝ) + -(j : ℝ)) / b.N - O.card / r)
    have := abs_sub (μ i) ((I.card : ℝ) * ((b.K : ℝ) - -(j : ℝ)) / b.m - I.card / r)
    have : 0 < ζ * T := by positivity
    linarith
  refine (three_error_density (e := ε * T^2) (R := ζ * T) (m := m) _
    (X := fun o => (familyCutoff b (s.family i) (M i) (L i) o : ℝ) - μ i -
        score (c i) ((chainOfOrders o).row 0))
    (Y := fun o => -(score (c i) ((chainOfOrders o).row j) - score (c i) ((chainOfOrders o).row 0)))
    (Z := fun o => score (centredError b.m (c i) u v) ((chainOfOrders o).row j))
    (by positivity) ?_ hm hres ?_ (hZ.trans hZ')).trans (le_of_eq ?_)
  · intro o
    have := score_eq_slabScore (b := b) hPi.2.le (c := c i) u v o hfe (s.params i).r
    dsimp only [m]
    change _ = _ + (μ i + (((I.card : ℝ) - O.card) / ((s.params i).r : ℝ) -
      u * (b.K + j) - v * (b.g - j))) + _ + _
    linarith
  · simp only [neg_sq]
    exact hY.trans hY'
  · dsimp only [ε]; field_simp

theorem density_mono_le {Ω : Type*} {A : Finset Ω} {E F : Ω → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ x ∈ A, E x → F x) {η : ℝ} (hF : density A F ≤ η) :
    density A E ≤ η := (density_mono_event h).trans hF

/-- Transfer of an event at one rank to the chains. -/
theorem rank_event_le {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    (hKm : b.K + b.K ≤ b.m) {D : Family a.n} (hD : Shifted D) {M L : ℕ} (hLM : L ≤ M)
    (hLK : L ≤ b.K) (hLg : L ≤ b.g) {j : ℤ} (hj : Feasible b j) (hj₀ : -(L : ℤ) < j) (hjL : j < L)
    (z : Row a.n → ℝ) (E : Row a.n → Prop) [DecidablePred E] {δ η : ℝ}
    (hE : ∀ t : ℤ, ∀ X, (j ≤ t ↔ X ∈ D) → E X → δ ≤ |(t : ℝ) - z X|)
    (h : density (univ : Finset (ChainOrders b)) (fun o => δ ≤
      |(familyCutoff b D M L o : ℝ) - z ((chainOfOrders o).row j)|) ≤ η) :
    density (b.rank j) E ≤ η := by
  classical
  have hlaw : density (b.rank j) E = density (univ : Finset (ChainOrders b))
      (fun o => E ((chainOfOrders o).row j)) := by
    rw [density_eq_expectation, density_eq_expectation]
    exact (chain_rank_law hm hK hj (fun X => if E X then (1 : ℝ) else 0)).symm
  rw [hlaw]
  refine density_mono_le (fun o _ ho => hE _ _ ?_ ho) h
  refine clippedCutoff_survival _ _ _ _ (by omega) hjL.le fun k hk hjk hp => ?_
  have hk₂ := (mem_Ioc.mp hk).2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hj
  exact chain_accept_down hm hD o hjk ⟨h₁, h₂, h₃, h₄⟩
    ⟨by omega, by omega, by omega, by omega⟩ hp

set_option maxHeartbeats 800000 in
/-- (28.1) in the form used in §28.2. -/
theorem slabTest_of_linear (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : LinearCutoff s K S M L μ c) (hR : RoundedCoefficients s K S c) :
    SlabTest s K S (fun i => insideSlab (Split.pure (s.params i) (K i)).m (c i))
      (fun i => outsideSlab (Split.pure (s.params i) (K i)).m (c i)) := by
  classical
  have key {B : ℝ} (hB : 0 < B) {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
      ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
      let b := Split.pure (s.params i) (K i)
      let z := slabScore (insideSlab b.m (c i)) (outsideSlab b.m (c i)) (s.params i).r
      ∀ (E : Row (s.params i).n → Prop) [DecidablePred E],
        (∀ t : ℤ, ∀ X, (j ≤ t ↔ X ∈ s.family i) → E X → ζ * S i ≤ |(t : ℝ) - z X|) →
          density (b.rank j) E ≤ η := by
    filter_upwards [cutoff_close_slabScore hs hc₁ hP hA hS hSH h hR hη hζ hB, h.clip,
      h.wide B, hP] with i hcl hclip hwide hPi j hj
    intro b z E _ hE
    obtain ⟨hf, hd⟩ := hcl j hj
    obtain ⟨hLM, hMK, hMg⟩ := hclip
    obtain ⟨j₁, j₂⟩ := abs_lt.mp (hj.trans_lt hwide)
    have hKm : b.K + b.K ≤ b.m := by
      change K i + K i ≤ (s.params i).t + (s.params i).r * K i
      have hr : 2 ≤ (s.params i).r := by have := (hs.1 i).1.1; omega
      nlinarith
    exact rank_event_le hPi.2.le hPi.1 hKm (hs.1 i).2.2.2.2.1 hLM (hLM.trans hMK)
      (hLM.trans hMg) hf (by exact_mod_cast j₁) (by exact_mod_cast j₂) z E hE hd
  obtain ⟨C, hC, hsq⟩ := h.square
  refine ⟨?_, ?_, ⟨4 * C, by positivity, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact h.mono.mono fun i h => insideSlab_segment h
  · exact h.mono.mono fun i h => outsideSlab_segment h
  · filter_upwards [hsq] with i h
    exact (slab_card_le (c i)).trans (by linarith)
  · intro ζ hζ B hB
    filter_upwards [key hB hζ hζ] with i h j hj
    refine h j hj _ fun t X ht hX => ?_
    have h₁ : t ≤ j - 1 := by
      have := mt ht.mp hX.1; omega
    have h₂ : (t : ℝ) ≤ j - 1 := by exact_mod_cast h₁
    rw [abs_sub_comm]
    exact le_trans (by linarith [hX.2]) (le_abs_self _)
  · intro ζ hζ B hB
    filter_upwards [key hB hζ hζ] with i h j hj
    refine h j hj _ fun t X ht hX => ?_
    have h₂ : (j : ℝ) ≤ t := by exact_mod_cast ht.mpr hX.1
    exact le_trans (by linarith [hX.2]) (le_abs_self _)
  · intro N ζ hζ B hB
    filter_upwards [key hB (ζ := 1 / (2 * (|N| + 1))) (by positivity) hζ, hS] with i h hS hN j hj
    refine h j hj _ fun t X ht hX => ?_
    have h₁ : t ≤ j - 1 := by
      have := mt ht.mp hX.1; omega
    have h₂ : (t : ℝ) ≤ j - 1 := by exact_mod_cast h₁
    have h₃ : 1 / (2 * (|N| + 1)) * S i ≤ 1 / 2 := by
      calc
        _ ≤ 1 / (2 * (|N| + 1)) * (|N| + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [le_abs_self N]
        _ = _ := by field_simp
    rw [abs_sub_comm]
    exact le_trans (by linarith [hX.2]) (le_abs_self _)
  · intro N ζ hζ
    filter_upwards [cutoff_close_slabScore hs hc₁ hP hA hS hSH h hR (η := 1 / 2)
      (ζ := ζ / (|N| + 1)) one_half_pos (by positivity) one_pos, hS] with i h hS hN
    obtain ⟨_, h⟩ := h 0 (by simp; linarith)
    let b := Split.pure (s.params i) (K i)
    have hne : (univ : Finset (ChainOrders b)).Nonempty := univ_nonempty
    obtain ⟨o, ho⟩ : ∃ o : ChainOrders b, |(familyCutoff b (s.family i) (M i) (L i) o : ℝ) -
        slabScore (insideSlab b.m (c i)) (outsideSlab b.m (c i)) (s.params i).r
          ((chainOfOrders o).row 0)| < ζ / (|N| + 1) * S i := by
      by_contra! hcon
      have : density (univ : Finset (ChainOrders b)) (fun o => ζ / (|N| + 1) * S i ≤
        |(familyCutoff b (s.family i) (M i) (L i) o : ℝ) -
          slabScore (insideSlab b.m (c i)) (outsideSlab b.m (c i)) (s.params i).r
            ((chainOfOrders o).row 0)|) = 1 := by
        unfold density
        rw [filter_true_of_mem fun o _ => hcon o, div_self]
        exact_mod_cast hne.card_pos.ne'
      change density (univ : Finset (ChainOrders b)) _ ≤ 1 / 2 at h
      rw [this] at h; norm_num at h
    let X := (chainOfOrders o).row 0
    refine ⟨((X ∩ insideSlab b.m (c i)).card : ℤ) - (X ∩ outsideSlab b.m (c i)).card -
      familyCutoff b (s.family i) (M i) (L i) o, ?_⟩
    have h₃ : ζ / (|N| + 1) * S i ≤ ζ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self N]) hζ.le
    refine le_trans (le_of_eq ?_) (ho.le.trans h₃)
    unfold slabScore
    push_cast
    congr 1
    ring

/-- **§28 from Lemma 28.1 on.** At a minimal width, with `S` its transition, a cutoff with
an additive approximation up to `o(S)` whose coefficients are rounded to `0`, `±1` forces
an eventual block. -/
theorem block_of_rounded (hs : s.Base) (hc₁ : 0 < c₁) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hP : PureWidths s K) (hA : AssumptionA s K c₁) (hClose : RelClose s K)
    (hMin : MinimalWidth s δ₀ K) (h : LinearCutoff s K (ShortWidth s δ₀ K) M L μ c)
    (hR : RoundedCoefficients s K (ShortWidth s δ₀ K) c) : s.EventuallyBlock := by
  have hSH := short_width_scale_small hs hP hc₁ hδ hA rank_ratios hClose
  have hS₁ (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ.le).1
    unfold ShortWidth
    exact_mod_cast this
  exact block_of_slabTest hs hc₁ hδ hP hA hClose hMin
    (slabTest_of_linear hs hc₁ hP hA (Eventually.of_forall hS₁) hSH h hR)

end WindowShort
