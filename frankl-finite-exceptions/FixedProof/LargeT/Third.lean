module

public import FixedProof.LargeT.First
public import FixedProof.LargeT.Second
public import FixedProof.LargeT.Mono
public import FixedProof.LargeT.Signs

@[expose] public section

open Finset
namespace LargeT
variable {r n t d m K : ℕ} {c : ℝ}

theorem mix {x C u v l : ℝ} (hC : 0 ≤ C) (l0 : 0 ≤ l) (l1 : l ≤ 1) (h1 : x ≤ C * Real.exp u) (h2 : x ≤ C * Real.exp v) :
    x ≤ C * Real.exp (l * u + (1 - l) * v) := by
  rcases le_total u v with h | h
  · exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC)
  · exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC)

theorem layer_none (h : m < K) : layer n d m K = ∅ :=
  filter_false_of_mem fun A _ hA => absurd (sz_le m A) (by omega)

/-- the share bound at `K+1` passes to all higher layers -/
theorem share_all (hm : m ≤ n) (hK : K + 1 ≤ d) (hd : d - K ≤ n - m) {F : Finset (Finset ℕ)} (hF : Out n m F) {s : ℝ}
    (h1 : (((layer n d m (K+1)).filter fun A => A ∈ F).card : ℝ) ≤ s * (layer n d m (K+1)).card) (h0 : (0:ℝ) < (layer n d m K).card)
    (j : ℕ) : (((layer n d m (K+(j+1))).filter fun A => A ∈ F).card : ℝ) ≤ s * (layer n d m (K+(j+1))).card := by
  induction j with
  | zero => exact h1
  | succ j ih =>
    have triv : (((layer n d m (K+(j+1+1))).filter fun A => A ∈ F).card : ℝ) ≤ (layer n d m (K+(j+1+1))).card := by
      exact_mod_cast card_filter_le _ _
    have zero : (layer n d m (K+(j+1+1))).card = 0 → (((layer n d m (K+(j+1+1))).filter fun A => A ∈ F).card : ℝ) ≤
        s * (layer n d m (K+(j+1+1))).card := fun h => by
      rw [h, Nat.cast_zero] at triv ⊢; linarith
    by_cases hj : K + (j+1+1) ≤ d
    swap
    · exact zero (layer_big (by omega))
    rcases Nat.eq_zero_or_pos (layer n d m (K+(j+1))).card with h | h
    · refine zero ?_
      have := layer_lc (n := n) (d := d) hm (show K ≤ K + (j+1) by omega)
      rw [h, zero_mul] at this
      have h3 : 0 < (layer n d m K).card := by exact_mod_cast h0
      exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp this)).resolve_right h3.ne'
    · have hjm : K + (j+1) ≤ m := by
        by_contra hcon
        rw [layer_none (by omega), card_empty] at h; omega
      have hp : (0:ℝ) < (layer n d m (K+(j+1))).card := by exact_mod_cast h
      have h2 := share_mono hm (show K + (j+1) + 1 ≤ d by omega) hjm (by omega) hF hp
      refine le_of_mul_le_mul_right (h2.trans ?_) hp
      calc _ ≤ s * (layer n d m (K+(j+1))).card * (layer n d m (K+(j+1)+1)).card :=
            mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)
        _ = _ := by rw [← add_assoc K (j+1) 1]; ring

theorem layer_pow (hm : m ≤ n) {z : ℝ} (hz : 0 ≤ z) (h0 : (0:ℝ) < (layer n d m K).card)
    (h1 : ((layer n d m (K+1)).card : ℝ) ≤ z * (layer n d m K).card) (j : ℕ) :
    ((layer n d m (K+j)).card : ℝ) ≤ z ^ j * (layer n d m K).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : ((layer n d m (K+j+1)).card : ℝ) * (layer n d m K).card ≤ (layer n d m (K+j)).card * (layer n d m (K+1)).card := by
      exact_mod_cast layer_lc (n := n) (d := d) hm (show K ≤ K + j by omega)
    have h3 : ((layer n d m (K+j+1)).card : ℝ) * (layer n d m K).card ≤ (z * (layer n d m (K+j)).card) * (layer n d m K).card := by
      refine h2.trans ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))
    have h4 := le_of_mul_le_mul_right h3 h0
    rw [← add_assoc]
    refine h4.trans ((mul_le_mul_of_nonneg_left ih hz).trans (le_of_eq (by ring)))

/-- the balance: what is missing at the cap is made up for above it -/
theorem missing_le {F : Finset (Finset ℕ)} (hF : F ⊆ Cn n d) (hc : (ball n d m K).card ≤ F.card) :
    ((layer n d m K).filter fun A => A ∉ F).card ≤ ∑ j ∈ range d, ((layer n d m (K+(j+1))).filter fun A => A ∈ F).card := by
  classical
  have h1 : F ⊆ (ball n d m K \ ((layer n d m K).filter fun A => A ∉ F)) ∪
      (range d).biUnion fun j => (layer n d m (K+(j+1))).filter fun A => A ∈ F := by
    intro A hA
    have hC := hF hA
    by_cases h : sz m A ≤ K
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_ball.mpr ⟨hC, h⟩, fun h2 => (mem_filter.mp h2).2 hA⟩)
    · have := sz_le_card (j := m) hC
      refine mem_union_right _ (mem_biUnion.mpr ⟨sz m A - K - 1, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_layer.mpr ⟨hC, by omega⟩, hA⟩⟩)
  have h2 : ((layer n d m K).filter fun A => A ∉ F) ⊆ ball n d m K := fun A hA => by
    obtain ⟨h, _⟩ := mem_filter.mp hA
    obtain ⟨h3, h4⟩ := mem_layer.mp h
    exact mem_ball.mpr ⟨h3, h4.le⟩
  have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_sdiff_of_subset h2] at h3
  have := card_le_card h2
  omega

theorem eq_ball {F : Finset (Finset ℕ)} (hF : F ⊆ Cn n d) (hc : (ball n d m K).card ≤ F.card)
    (h : ∀ j, ((layer n d m (K+(j+1))).filter fun A => A ∈ F).card = 0) : F = ball n d m K := by
  refine eq_of_subset_of_card_le (fun A hA => ?_) hc
  have hC := hF hA
  refine mem_ball.mpr ⟨hC, ?_⟩
  by_contra hcon
  have h1 := h (sz m A - K - 1)
  rw [card_eq_zero] at h1
  have : A ∈ (layer n d m (K+(sz m A - K - 1 + 1))).filter fun A => A ∈ F :=
    mem_filter.mpr ⟨mem_layer.mpr ⟨hC, by omega⟩, hA⟩
  rw [h1] at this; exact notMem_empty _ this

/-- the purely numerical part of Step 3 -/
theorem step3 {ξ L₀ C : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hL : 0 < L₀) (hC : 0 < C) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ (L δ : ℝ) (x : ℕ → ℝ), L₀ ≤ L → 0 < δ → δ ≤ ζ →
    (∀ j, x j ≤ C * δ ^ 2 * Real.exp ((1 + ξ / 4) * L * ((j + 1 : ℕ) : ℝ))) →
    (∀ j, x j ≤ C * Real.exp (-((1 + 3 / 4 * ξ) * L * ((j + 1 : ℕ) : ℝ)))) → ∀ N, ∑ j ∈ range N, x j ≤ δ / 2 := by
  obtain ⟨S, hS, hs⟩ := sum_exp_le (show 0 < ξ * L₀ / 8 by positivity)
  refine ⟨Real.exp (-(12 / ξ) * Real.log (2 * C * S)), Real.exp_pos _, fun L δ x hLL hδ hδ1 h1 h2 N => ?_⟩
  have hl : Real.log δ ≤ -(12 / ξ) * Real.log (2 * C * S) := (Real.log_le_iff_le_exp hδ).mpr hδ1
  have hδe : δ ^ 2 = Real.exp (2 * Real.log δ) := by
    rw [show (2:ℝ) * Real.log δ = ((2:ℕ):ℝ) * Real.log δ by norm_num, Real.exp_nat_mul, Real.exp_log hδ]
  have small : Real.exp (ξ / 12 * Real.log δ) ≤ 1 / (2 * C * S) := by
    have h3 : ξ / 12 * Real.log δ ≤ -Real.log (2 * C * S) := by
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ ξ / 12 by positivity)
      have e : ξ / 12 * (-(12 / ξ) * Real.log (2 * C * S)) = -Real.log (2 * C * S) := by field_simp
      linarith
    refine (Real.exp_le_exp.mpr h3).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have term : ∀ j, x j ≤ C * δ * Real.exp (ξ / 12 * Real.log δ) * Real.exp (-(ξ * L₀ / 8 * j)) := fun j => by
    have h3 := h1 j
    rw [hδe, mul_assoc, ← Real.exp_add] at h3
    refine (mix (l := 1 / 2 + ξ / 24) hC.le (by linarith) (by linarith) h3 (h2 j)).trans ?_
    rw [mul_assoc C, mul_assoc C, mul_assoc δ]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc _ ≤ Real.exp (Real.log δ + (ξ / 12 * Real.log δ + -(ξ * L₀ / 8 * j))) := by
          apply Real.exp_le_exp.mpr
          have j1 : (0:ℝ) ≤ j := Nat.cast_nonneg _
          have e : (1 / 2 + ξ / 24) * (2 * Real.log δ + (1 + ξ / 4) * L * ((j + 1 : ℕ) : ℝ)) +
              (1 - (1 / 2 + ξ / 24)) * -((1 + 3 / 4 * ξ) * L * ((j + 1 : ℕ) : ℝ)) =
              Real.log δ + ξ / 12 * Real.log δ - ξ * (4 - ξ) / 24 * (L * (j + 1)) := by push_cast; ring
          rw [e]
          have h4 : L₀ * j ≤ L * (j + 1) := mul_le_mul hLL (by linarith) j1 (by linarith)
          have h6 : 0 ≤ 4 - ξ := by linarith
          have h5 : ξ / 8 * (L₀ * j) ≤ ξ * (4 - ξ) / 24 * (L * (j + 1)) :=
            mul_le_mul (by nlinarith) h4 (by positivity) (by positivity)
          linarith
      _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hδ]
  calc ∑ j ∈ range N, x j ≤ ∑ j ∈ range N, C * δ * Real.exp (ξ / 12 * Real.log δ) * Real.exp (-(ξ * L₀ / 8 * j)) :=
        sum_le_sum fun j _ => term j
    _ ≤ C * δ * Real.exp (ξ / 12 * Real.log δ) * S := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hs _) (by positivity)
    _ ≤ C * δ * (1 / (2 * C * S)) * S := by gcongr
    _ = _ := by field_simp

/-- **Proposition 17** -/
theorem prop17 (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) : Sm fun κ => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ m K : ℕ, m = t + r * K → |(m:ℝ) - w| ≤ κ * t →
    ∀ F : Finset (Finset ℕ), Rows n t d (fun _ : Fin r => F) → Out n m F → (ball n d m K).card ≤ F.card →
    (((layer n d m K).filter fun A => A ∉ F).card : ℝ) ≤ κ * (layer n d m K).card → F = ball n d m K := by
  obtain ⟨ξ, hξ, hξ1, hsig⟩ := two_signs r hr hc
  obtain ⟨C₂, hC₂, s2⟩ := step2 r hr hc hξ hξ1 hsig
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, L₀ = Real.log (1 + c) := ⟨_, rfl⟩
  have L₀0 : 0 < L₀ := by rw [hL₀]; exact Real.log_pos (by linarith)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (2 * (r - 1)) ^ 4 := ⟨_, rfl⟩
  have hr1 : (0:ℝ) < r - 1 := by linarith
  have C₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨ζ, hζ, s3⟩ := step3 hξ hξ1 L₀0 (show 0 < C₁ + C₂ by positivity)
  refine ((((step1 r hr hc).and s2).and (good_prob r hc)).and ((Sm.pos.and (Sm.lin (24 / c ^ 2) (show (0:ℝ) < 1 by norm_num))).and
    (((Sm.lin 1 hζ).and (Sm.lin 2 (show (0:ℝ) < 1 by norm_num))).and (Sm.lin (24 / c ^ 2) (show 0 < ξ * L₀ / 4 by positivity))))).imp ?_
  rintro κ ⟨⟨⟨⟨T₁, s1⟩, T₂, s2⟩, T₃, gp⟩, ⟨hκ, k1⟩, ⟨k2, k3⟩, k4⟩
  refine ⟨T₁ + T₂ + T₃ + ⌈1 / κ⌉₊, fun n t d ρ a b w P ht m K hmK hm F hF hO hcard hmiss => ?_⟩
  have hK := cap_of_m P hκ.le hmK hm
  have h1 := s1 n t d ρ a b w P (by omega) m K hmK hm F hF
  obtain ⟨hmn, hKd, hdn, -⟩ := gp n t d ρ a b w P (by omega) m K hmK hm
  obtain ⟨-, -, W0, -, W1⟩ := ratio_near P hκ k1 (ceil_mul hκ (by omega)) hm hK
  have hsplit : (((layer n d m K).filter fun A => A ∈ F).card : ℝ) + ((layer n d m K).filter fun A => A ∉ F).card = (layer n d m K).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := layer n d m K) (fun A => A ∈ F)
  have hhalf : ((layer n d m K).card : ℝ) ≤ 2 * ((layer n d m K).filter fun A => A ∈ F).card := by nlinarith
  have h2 := s2 n t d ρ a b w P (by omega) m K hmK hm F hF hhalf
  have hbal := missing_le (hF.1 ⟨0, by omega⟩) hcard
  have hbal : (((layer n d m K).filter fun A => A ∉ F).card : ℝ) ≤ ∑ j ∈ range d, (((layer n d m (K+(j+1))).filter fun A => A ∈ F).card : ℝ) := by
    exact_mod_cast hbal
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (layer n d m K).card := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((layer n d m K).filter fun A => A ∉ F).card := ⟨_, rfl⟩
  rw [← hW] at W0 W1 h1 h2 hmiss
  rw [← hM] at h1 hbal hmiss
  obtain ⟨L, hL⟩ : ∃ L, L = r * Real.log ρ := ⟨_, rfl⟩
  have ρ1 := P.rho1
  have LL₀ : L₀ ≤ L := by
    have h1 : L₀ ≤ Real.log ρ := by rw [hL₀]; exact Real.log_le_log (by linarith) P.rlo
    rw [hL]; nlinarith
  have hZ : ρ ^ r = Real.exp L := by rw [hL, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hz : ((layer n d m (K+1)).card : ℝ) ≤ Real.exp ((1 + ξ / 4) * L) * W := by
    refine W1.trans (mul_le_mul_of_nonneg_right ?_ W0.le)
    rw [hZ]
    calc _ ≤ Real.exp L * Real.exp (24 / c ^ 2 * κ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (24 / c ^ 2 * κ)]
      _ ≤ _ := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : ξ * L₀ ≤ ξ * L := by gcongr
          linarith
  have hpow : ∀ j, ((layer n d m (K+j)).card : ℝ) ≤ Real.exp ((1 + ξ / 4) * L * j) * W := fun j => by
    have := layer_pow hmn (Real.exp_pos ((1 + ξ / 4) * L)).le (by rw [← hW]; exact W0) (by rw [← hW]; exact hz) j
    rw [← hW, ← Real.exp_nat_mul, mul_comm (j:ℝ)] at this; exact this
  have h1' : (((layer n d m (K+1)).filter fun A => A ∈ F).card : ℝ) ≤ C₁ * (M / W) ^ 2 * (layer n d m (K+1)).card := by
    rcases (Nat.cast_nonneg (α := ℝ) (layer n d m (K+1)).card).eq_or_lt with h | h
    · rw [← h, mul_zero, h]; exact_mod_cast card_filter_le _ _
    · rw [div_le_iff₀ h, ← hC₁] at h1; exact h1
  have s4 := share_all hmn hKd hdn hO h1' (by rw [← hW]; exact W0)
  have M0 : 0 ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  rcases M0.eq_or_lt with h | h
  · refine eq_ball (hF.1 ⟨0, by omega⟩) hcard fun j => ?_
    have := s4 j
    rw [← h, zero_div] at this
    have h5 : (((layer n d m (K+(j+1))).filter fun A => A ∈ F).card : ℝ) ≤ 0 := by
      refine this.trans (le_of_eq (by ring))
    exact_mod_cast le_antisymm h5 (Nat.cast_nonneg _)
  · exfalso
    have h6 := s3 L (M / W) (fun j => (((layer n d m (K+(j+1))).filter fun A => A ∈ F).card : ℝ) / W) LL₀ (by positivity)
      (by rw [div_le_iff₀ W0]; exact hmiss.trans (mul_le_mul_of_nonneg_right (by linarith) W0.le))
      (fun j => by
        rw [div_le_iff₀ W0]
        calc _ ≤ _ := s4 j
          _ ≤ C₁ * (M / W) ^ 2 * (Real.exp ((1 + ξ / 4) * L * ((j+1 : ℕ) : ℝ)) * W) :=
              mul_le_mul_of_nonneg_left (hpow (j+1)) (by positivity)
          _ ≤ (C₁ + C₂) * (M / W) ^ 2 * (Real.exp ((1 + ξ / 4) * L * ((j+1 : ℕ) : ℝ)) * W) := by gcongr; linarith
          _ = _ := by ring)
      (fun j => by
        rw [div_le_iff₀ W0]
        have h7 := h2 (j+1) (by omega)
        rw [← hL] at h7
        refine h7.trans (mul_le_mul_of_nonneg_right ?_ W0.le)
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) d
    rw [← sum_div, div_le_iff₀ W0] at h6
    have : M / W / 2 * W = M / 2 := by field_simp
    linarith

end LargeT
