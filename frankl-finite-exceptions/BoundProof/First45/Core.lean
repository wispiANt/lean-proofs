module

public import BoundProof.First45.Weights
public import BoundProof.First45.Energy
public import BoundProof.First45.Label

@[expose] public section

open Finset
namespace First45
variable {a B Y δ : ℝ} {I r t n N d J s Q : ℕ} {D Kf : Finset (Finset ℕ)} {π : Fin (2*Q+1) → ℝ}

/-- `Σ τ (1 - τ)`, multiplied by the length of a cell -/
noncomputable def gg (r s Q : ℕ) (π : Fin (2*Q+1) → ℝ) : ℝ := (s:ℝ)/r * ∑ c : Fin (2*Q), tau π c * (1 - tau π c)

theorem gg_nonneg (h0 : ∀ a, 0 ≤ π a) (h1 : ∑ a, π a = 1) : 0 ≤ gg r s Q π :=
  mul_nonneg (by positivity) (sum_nonneg fun c _ => mul_nonneg (tau_nonneg h0 _) (by have := tau_le h0 h1 c.val; linarith))

theorem energy_small (H : Rt a B Y δ I r t N d J) (hn : N + t = n) (hs : Q*s ≤ N - r*J) (hs' : N - r*J + Q*s ≤ n)
    (hY : (Q:ℝ)*s ≤ Y*r) {L ε u₁ : ℝ} (hLd : L = Real.log (rE r N d J / rA r t J)) (hL : 0 < L) {M I₁ l₀ : ℕ} (hI : I₁ + M ≤ I)
    (hl : l₀ ≤ I) (h0 : ∀ a, 0 ≤ π a) (h1 : ∑ a, π a = 1) (hW : 0 < Wt r t N d J) (hδ : 0 ≤ δ) (hY0 : 0 ≤ Y)
    (hD : (model n d (N-r*J) J).card ≤ D.card) (hbad : ((D \ Kf).card : ℝ) ≤ u₁ * Wt r t N d J)
    (hK : ∀ X ∈ Kf, X ⊆ range n ∧ X.card = d ∧ |((X \ range (N-r*J)).card:ℝ) - J| ≤ I₁ ∧
      ∑ c : Fin (2*Q), (X ∩ cell (N-r*J) s Q c).card ≤ M ∧ ∑ a, π a * U r N X (gp (N-r*J) s Q a) ≤ ε)
    (hu0 : 0 ≤ u₁) (hu : 2*δ + Real.exp (-(L*l₀)) + u₁ ≤ 1/2) :
    rA r t J*L^2/2 * gg r s Q π ≤ 2*δ + L*ε + 2*Y*δ + 2*(2*δ + Real.exp (-(L*l₀)) + u₁) := by
  classical
  have H0 := H.toRt0
  have r0 : (0:ℝ) < r := H0.facts.1
  have hJN : r*J ≤ N := (Nat.mul_le_mul_left r (by omega)).trans H0.JN
  set W := Wt r t N d J with hWd
  set c₀ := rA r t J*L^2/2 with hc₀
  have b1 := total H0 hn hs hs' hY hLd hL (fun c => tau π c - if Q ≤ c.val then 1 else 0) hI Kf (ε := ε) fun X hX => by
    obtain ⟨x1, x2, x3, x4, x5⟩ := hK X hX
    refine ⟨x1, x2, x3, x4, ?_⟩
    rwa [weighted H0.r1 hs (J := J) (by omega) h1 X] at x5
  have b2 : ∏ c : Fin (2*Q), Real.exp (ph Q ((s:ℝ)/r) (rA r t J) (rE r N d J) L (tau π c - if Q ≤ c.val then 1 else 0) c) ≤
      Real.exp (2*Y*δ - c₀*gg r s Q π) := by
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hη : (0:ℝ) ≤ (s:ℝ)/r := by positivity
    refine (sum_le_sum fun c _ => ph_le hη H0.pos.1 H0.pos.2 hL hLd (κ := kp r t N d J) (by unfold kp; rw [hLd])
      (tau_nonneg h0 c.val) (tau_le h0 h1 c.val)).trans ?_
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have k1 := H.kap
    have k2 : ((2*Q:ℕ):ℝ)*((s:ℝ)/r*|kp r t N d J|) ≤ 2*Y*δ := by
      have : (Q:ℝ)*((s:ℝ)/r) ≤ Y := by rw [← mul_div_assoc, div_le_iff₀ r0]; exact hY
      push_cast
      calc _ = 2*((Q:ℝ)*((s:ℝ)/r))*|kp r t N d J| := by ring
        _ ≤ 2*Y*δ := by gcongr
    have k3 : (s:ℝ)/r*c₀*∑ c : Fin (2*Q), tau π c*(1 - tau π c) = c₀*gg r s Q π := by unfold gg; ring
    rw [k3]; linarith
  have hrho : 0 < 1 - Real.exp (-L) := by
    have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hrho1 : 1 - Real.exp (-L) ≤ 1 := by have := Real.exp_pos (-L); linarith
  have b3 := (model_lower H0 hn hY0 hLd hL hl).trans (Nat.cast_le.mpr hD)
  have b4 : (D.card:ℝ) ≤ (D \ Kf).card + Kf.card := by exact_mod_cast card_le_card_sdiff_add_card
  set S := c₀*gg r s Q π with hS
  -- compare
  have b5 : W * Real.exp (-(2*δ)) * (1 - Real.exp (-(L*l₀))) ≤ W * (u₁ + Real.exp (2*δ + L*ε + 2*Y*δ - S)) := by
    have e1 : (Kf.card:ℝ) ≤ W * Real.exp (2*δ + L*ε + 2*Y*δ - S) / (1 - Real.exp (-L)) := by
      refine b1.trans ((mul_le_mul_of_nonneg_left b2 (by positivity)).trans (le_of_eq ?_))
      rw [show 2*δ + L*ε + 2*Y*δ - S = 2*δ + L*ε + (2*Y*δ - S) by ring, Real.exp_add, Real.exp_add]; ring
    have e2 := b3.trans (b4.trans (add_le_add hbad e1))
    have e3 := mul_le_mul_of_nonneg_right e2 hrho.le
    have e4 : u₁*W*(1 - Real.exp (-L)) ≤ u₁*W := mul_le_of_le_one_right (by positivity) hrho1
    have e5 : W * Real.exp (-(2*δ)) * ((1 - Real.exp (-(L*l₀)))/(1 - Real.exp (-L))) * (1 - Real.exp (-L)) =
        W * Real.exp (-(2*δ)) * (1 - Real.exp (-(L*l₀))) := by field_simp
    have e6 : (u₁*W + W * Real.exp (2*δ + L*ε + 2*Y*δ - S) / (1 - Real.exp (-L))) * (1 - Real.exp (-L)) =
        u₁*W*(1 - Real.exp (-L)) + W * Real.exp (2*δ + L*ε + 2*Y*δ - S) := by field_simp
    rw [e5, e6] at e3
    linarith
  rw [mul_assoc] at b5
  have b6 := le_of_mul_le_mul_left b5 hW
  set u := 2*δ + Real.exp (-(L*l₀)) + u₁ with hud
  have b7 : 1 - u ≤ Real.exp (2*δ + L*ε + 2*Y*δ - S) := by
    have f1 := Real.add_one_le_exp (-(2*δ))
    have f2 := Real.exp_pos (-(L*l₀))
    have f3 : Real.exp (-(2*δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hu00 : 0 ≤ u := by have := Real.exp_pos (-(L*l₀)); linarith
  have b8 : Real.exp (-(2*u)) ≤ 1 - u := by
    have g1 := Real.add_one_le_exp (2*u)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith
  have b9 := Real.exp_le_exp.mp (b8.trans b7)
  linarith

/-- **a full rank**: nearly all members lie in one model -/
theorem one_model (hr : 0 < r) (hs : Q*s ≤ N - r*J) (hJN : r*J ≤ N) (hY : (Q:ℝ)*s ≤ Y*r) (hYJ : Y ≤ J)
    {ε y q : ℝ} (h0 : ∀ a, 0 ≤ π a) (h1 : ∑ a, π a = 1) (hq : 0 ≤ q) (hy : 0 < y) (hε : 0 ≤ ε)
    (hsub : ∀ X ∈ D, X ⊆ range n ∧ X.card = d)
    (hK : ∀ X ∈ Kf, ∑ a, π a * U r N X (gp (N-r*J) s Q a) ≤ ε)
    (hcnt : ∀ i, ((Kf.filter fun X => i ∈ X).card : ℝ) ≤ q/r) :
    ∃ K : ℕ, (K:ℝ) ≤ J + Y + (ε + 2*gg r s Q π + y) ∧ (J:ℝ) - Y - 1 ≤ K ∧
      ((D \ model n d (N-r*K) K).card : ℝ) ≤ (D \ Kf).card + 2*gg r s Q π*q/y + (ε + 2*gg r s Q π + y)*q := by
  classical
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have hG := gg_nonneg (r := r) (s := s) h0 h1
  obtain ⟨a₀, ha, hcr⟩ := cross (J := J) hr hs (N := N) (by omega) h0 h1
  set P := N - r*J with hP
  set p := gp P s Q a₀ with hp
  set ε' := ε + 2*gg r s Q π + y with hε'
  have hε'0 : 0 ≤ ε' := by linarith
  have hPR : (P:ℝ) = N - r*J := by rw [hP, Nat.cast_sub hJN]; push_cast; ring
  have hNp : ((N:ℝ) - p)/r = J + ((Q:ℝ) - a₀)*s/r := by
    rw [hp, gp_real hs, hPR]; field_simp; ring
  have hoff : |((Q:ℝ) - a₀)*s/r| ≤ Y := by
    rw [abs_div, abs_of_pos r0, div_le_iff₀ r0, abs_mul, abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg s)) hY
    have : (a₀:ℝ) ≤ 2*Q := by exact_mod_cast ha
    have : (0:ℝ) ≤ a₀ := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨o1, o2⟩ := abs_le.mp hoff
  set v := ((N:ℝ) - p)/r + ε' with hv
  have hv0 : 0 ≤ v := by rw [hv, hNp]; linarith
  set K := ⌊v⌋₊ with hKd
  have K1 : (K:ℝ) ≤ v := Nat.floor_le hv0
  have K2 : v < K + 1 := Nat.lt_floor_add_one v
  refine ⟨K, by rw [hv, hNp] at K1; linarith, by rw [hv, hNp] at K2; linarith, ?_⟩
  let f : Finset ℕ → ℝ := fun X => 2 * ∑ c : Fin (2*Q), tau π c * (1 - tau π c) * (X ∩ cell P s Q c).card
  have g0 : ∀ c : Fin (2*Q), 0 ≤ tau π c * (1 - tau π c) := fun c =>
    mul_nonneg (tau_nonneg h0 _) (by have := tau_le h0 h1 c.val; linarith)
  have hf0 : ∀ X, 0 ≤ f X := fun X => mul_nonneg (by norm_num) (sum_nonneg fun c _ => mul_nonneg (g0 c) (Nat.cast_nonneg _))
  have hfs : ∑ X ∈ Kf, f X ≤ 2*gg r s Q π*q := by
    change ∑ X ∈ Kf, 2 * ∑ c : Fin (2*Q), tau π c * (1 - tau π c) * ((X ∩ cell P s Q c).card:ℝ) ≤ _
    rw [← mul_sum, sum_comm]
    have : ∑ c : Fin (2*Q), ∑ X ∈ Kf, tau π c * (1 - tau π c) * ((X ∩ cell P s Q c).card:ℝ) ≤ gg r s Q π*q := by
      unfold gg
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun c _ => ?_
      rw [← mul_sum]
      have := mul_le_mul_of_nonneg_left (weighted_count Kf (cell P s Q c) hcnt) (g0 c)
      rw [cell_card] at this
      refine this.trans (le_of_eq ?_); ring
    linarith
  have hmk := markov Kf f (fun X _ => hf0 X) hy hfs
  -- the labels between the two cuts
  let T := Ico (N-r*K) p
  have hT : (T.card:ℝ) ≤ r*ε' := by
    rw [Nat.card_Ico]
    have h2 : (r:ℝ)*K ≤ N - p + r*ε' := by
      have := mul_le_mul_of_nonneg_left K1 r0.le
      rwa [hv, mul_add, mul_div_cancel₀ _ r0.ne'] at this
    rcases le_total p (N-r*K) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub h]
      have h3 : (N:ℝ) - r*K ≤ (N-r*K:ℕ) := by
        have : N ≤ (N-r*K) + r*K := by omega
        have : (N:ℝ) ≤ (N-r*K:ℕ) + r*K := by exact_mod_cast this
        linarith
      linarith
  have hcov : D \ model n d (N-r*K) K ⊆ (D \ Kf) ∪ ((Kf.filter fun X => y ≤ f X) ∪ T.biUnion fun i => Kf.filter fun X => i ∈ X) := by
    intro X hX
    obtain ⟨hX, hm⟩ := mem_sdiff.mp hX
    by_cases hKf : X ∈ Kf
    · refine mem_union_right _ ?_
      by_cases hfy : y ≤ f X
      · exact mem_union_left _ (mem_filter.mpr ⟨hKf, hfy⟩)
      · refine mem_union_right _ ?_
        have h2 := hcr X
        have h3 := hK X hKf
        have h4 : 2 * ∑ c : Fin (2*Q), tau π c * (1 - tau π c) * ((X ∩ cell P s Q c).card + (s:ℝ)/r) = f X + 2*gg r s Q π := by
          change _ = 2 * _ + _
          unfold gg
          simp only [mul_add, sum_add_distrib]
          rw [← sum_mul]; ring
        rw [h4] at h2
        have h5 : ((X \ range p).card:ℝ) < K + 1 := by
          have : U r N X p ≤ ε' := by push Not at hfy; linarith
          unfold U at this; linarith
        have h5 : (X \ range p).card ≤ K := by have : (X \ range p).card < K + 1 := by exact_mod_cast h5
                                               omega
        have h6 : K < (X \ range (N-r*K)).card := by
          by_contra h
          exact hm (mem_model.mpr ⟨(hsub X hX).1, (hsub X hX).2, by omega⟩)
        by_contra hno
        have h7 : X \ range (N-r*K) ⊆ X \ range p := by
          intro i hi
          obtain ⟨i1, i2⟩ := mem_sdiff.mp hi
          refine mem_sdiff.mpr ⟨i1, fun h => hno ?_⟩
          rw [mem_range] at i2 h
          exact mem_biUnion.mpr ⟨i, mem_Ico.mpr ⟨by omega, h⟩, mem_filter.mpr ⟨hKf, i1⟩⟩
        have := card_le_card h7
        omega
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hX, hKf⟩)
  have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) _)))
  push_cast at h2
  have h3 : ∑ i ∈ T, ((Kf.filter fun X => i ∈ X).card:ℝ) ≤ ε'*q := by
    refine (sum_le_sum fun i _ => hcnt i).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hT (by positivity)).trans (le_of_eq ?_)
    field_simp
  linarith

end First45
