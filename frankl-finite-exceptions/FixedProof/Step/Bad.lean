module

public import FixedProof.Step.Slab

@[expose] public section

/-! (11.1) with explicit constants, from Lemma 30 and (Step). -/
open Finset
open scoped BigOperators Pointwise

namespace Last

theorem sq_sub_le {x y : ℝ} : y ^ 2 ≤ 2 * x ^ 2 + 2 * (x - y) ^ 2 := by nlinarith [sq_nonneg (2 * x - y)]

set_option maxHeartbeats 1000000 in
/-- **(11.1).** The slabs of (Step) have at most `C₁ S²` labels, and up to a proportion `ε' S² / θ²` of `W₀` a set `X` of offset `j` lies
in `F` exactly if `j ≤ Z(X) - μ`, up to an error `θ`. -/
theorem Cut.bad_step {r : ℕ} (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (A : ℕ) (ε' : ℝ), 1 ≤ A → 0 < ε' →
    ∃ (ε : ℝ) (D : ℕ) (η₀ : ℝ), 0 < ε ∧ 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ → StepAt r n m d K h F δ₀ ε D →
      ∃ a b : ℕ, a ≤ m ∧ m + b ≤ n ∧ (a : ℝ) + b ≤ C₁ * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
        (∃ T : Equiv.Perm (Fin n) → ℤ, avg n m (fun σ => ((T σ : ℝ) - (lin (slab m a b) (chain m d σ K) - ((a : ℝ) - b) / r)) ^ 2) ≤
          ε' * (transition r m d K F δ₀ : ℝ) ^ 2) ∧
        ∀ j : ℤ, |j| ≤ (A * transition r m d K F δ₀ : ℕ) → ∀ θ : ℝ, 0 < θ →
          pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ Bad r m K a b F θ X) ≤ weight n d m K * (ε' * (transition r m d K F δ₀ : ℝ) ^ 2 / θ ^ 2) := by
  obtain ⟨δ₁, d1, HP⟩ := Cut.predict hr
  obtain ⟨C, C0, HP⟩ := HP 1 le_rfl
  refine ⟨δ₁, d1, fun δ₀ δ0 hδ => ⟨2 * C + 2, by linarith, fun A ε' hA ε0 => ?_⟩⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 2 * C + 2 := ⟨_, rfl⟩
  have C10 : 0 < C₁ := by rw [hC₁]; linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨ε₂, h2⟩ : ∃ ε₂, ε₂ = min 1 (ε' / (24 * E)) := ⟨_, rfl⟩
  have e20 : 0 < ε₂ := by rw [h2]; positivity
  have e21 : ε₂ ≤ 1 := h2 ▸ min_le_left _ _
  have e22 : 12 * ε₂ * E ≤ ε' / 2 := by
    calc _ ≤ 12 * (ε' / (24 * E)) * E := by gcongr; exact h2 ▸ min_le_right _ _
      _ = _ := by field_simp; norm_num
  obtain ⟨B, hB⟩ : ∃ B, B = 24 * C₁ ^ 2 + 16 * (A : ℝ) ^ 2 * C₁ := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (1 / (A : ℝ)) (ε' / (2 * E * B)) := ⟨_, rfl⟩
  have k0 : 0 < κ := by rw [hκ]; positivity
  have k1 : κ * A ≤ 1 := by
    calc _ ≤ 1 / (A : ℝ) * A := by gcongr; exact hκ ▸ min_le_left _ _
      _ = 1 := by field_simp
  have k2 : κ ≤ 1 := by nlinarith
  have k3 : B * κ ^ 2 * E ≤ ε' / 2 := by
    calc _ ≤ B * (ε' / (2 * E * B)) * E := by
          gcongr
          calc κ ^ 2 ≤ κ := by nlinarith
            _ ≤ _ := hκ ▸ min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨D₀, ηa, _, ha0, HP⟩ := HP δ₀ δ0 hδ ε₂ e20
  obtain ⟨ηb, hb0, HT⟩ := Cut.trans_spec hr δ0 k0 k2
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨ε₂, max D₀ A, min (min ηa ηb) (1 / (1000000 * r)), e20, by positivity, fun {n t u d m K h η F} c hη hst => ?_⟩
  have y1 := (hη.trans (min_le_left _ _)).trans (min_le_left _ _)
  have y2 := (hη.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hs : 1000000 * r * η ≤ 1 := by
    have := hη.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨S1, _, SH, _⟩ := HT c y2
  obtain ⟨L, a, b, hL, hLH, hal, hbl, hsl⟩ := hst
  set S := transition r m d K F δ₀
  have L1 : D₀ * S ≤ L := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hL
  have L2 : A * S ≤ L := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hL
  obtain ⟨p1, _, p3, p4, _⟩ := HP c y1 L L1 hLH _ rfl
  set v := proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K)
  have S1' : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have m0 := c.m0'; have hh := c.hh; have H0 := c.HH0; have W0 := c.W0
  have ab : (a : ℝ) + b ≤ C₁ * (S : ℝ) ^ 2 := by
    rw [← slab_normSq (n := n) hal hbl]
    have : normSq (slab m a b : Fin n → ℝ) ≤ 2 * normSq v + 2 * normSq (fun x => v x - slab m a b x) := by
      unfold normSq; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun x _ => sq_sub_le
    have : 2 * (ε₂ * (S : ℝ) ^ 2) ≤ 2 * (1 * (S : ℝ) ^ 2) := by gcongr
    rw [hC₁]; linarith
  have star := c.star hal hbl p1 p4 hsl
  set EE := 6 * ε₂ * (S : ℝ) ^ 2 + 12 * (((a : ℝ) + b) * h) ^ 2 with hEE
  have e1 : ((a : ℝ) + b) * h ≤ C₁ * S * κ := by
    calc _ ≤ C₁ * (S : ℝ) ^ 2 * HH h m := by gcongr; exact c.h_le_HH
      _ = C₁ * S * (S * HH h m) := by ring
      _ ≤ _ := by gcongr
  have e2 : (((a : ℝ) + b) * h) ^ 2 ≤ (C₁ * S * κ) ^ 2 := by gcongr
  have tot : 2 * EE + 16 * ((A * S : ℕ) : ℝ) ^ 2 * (a + b) / m ≤ (12 * ε₂ + B * κ ^ 2) * (S : ℝ) ^ 2 := by
    have e3 : ((A * S : ℕ) : ℝ) ^ 2 * (a + b) / m ≤ (A : ℝ) ^ 2 * C₁ * κ ^ 2 * (S : ℝ) ^ 2 := by
      have h1 : 1 / (m : ℝ) ≤ HH h m ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) c.P_le_HH 2
        rwa [div_pow, one_pow, Real.sq_sqrt m0.le] at this
      have h2 : (S * HH h m) ^ 2 ≤ κ ^ 2 := by gcongr
      calc _ = ((A * S : ℕ) : ℝ) ^ 2 * (a + b) * (1 / m) := by ring
        _ ≤ ((A * S : ℕ) : ℝ) ^ 2 * (C₁ * (S : ℝ) ^ 2) * HH h m ^ 2 := by gcongr
        _ = (A : ℝ) ^ 2 * C₁ * (S * HH h m) ^ 2 * (S : ℝ) ^ 2 := by push_cast; ring
        _ ≤ _ := by gcongr
    have : 16 * ((A * S : ℕ) : ℝ) ^ 2 * (a + b) / m = 16 * (((A * S : ℕ) : ℝ) ^ 2 * (a + b) / m) := by ring
    rw [this, hEE, hB]; nlinarith
  have tot2 : E * (12 * ε₂ + B * κ ^ 2) ≤ ε' := by linarith
  have EE0 : 0 ≤ EE := by positivity
  have sm : 12 * ε₂ + B * κ ^ 2 ≤ ε' := le_trans (le_mul_of_one_le_left (by positivity) E1) tot2
  refine ⟨a, b, hal, hbl, hC₁ ▸ ab, ⟨cutoff r m d K L F, star.trans ?_⟩, fun j hj θ hθ => ?_⟩
  · have : 0 ≤ 16 * ((A * S : ℕ) : ℝ) ^ 2 * (a + b) / m := by positivity
    calc EE ≤ (12 * ε₂ + B * κ ^ 2) * (S : ℝ) ^ 2 := by linarith
      _ ≤ _ := by gcongr
  · have jH : ((A * S : ℕ) : ℝ) * HH h m ≤ 1 := by
      calc _ = A * (S * HH h m) := by push_cast; ring
        _ ≤ A * κ := by gcongr
        _ ≤ 1 := by linarith
    obtain ⟨g1, _, g3, _⟩ := c.rank_down hs jH
    have hj' := abs_le.mp hj
    have bL : (A * S : ℤ) < ((r - 1 : ℕ) * L : ℤ) := by
      have h1 : 2 * L ≤ (r - 1) * L := Nat.mul_le_mul_right _ (by omega)
      have h2 : 1 ≤ A * S := Nat.mul_pos hA S1
      exact_mod_cast (by omega : A * S < (r - 1) * L)
    push_cast at hj'
    have L2' : (A * S : ℤ) ≤ L := by exact_mod_cast L2
    have cast : ((rank K j : ℕ) : ℝ) = K + j := by
      have : ((rank K j : ℕ) : ℤ) = K + j := by have : (A * S : ℤ) ≤ K := by exact_mod_cast g1
                                                unfold rank; omega
      exact_mod_cast this
    have hst := start_mem_slice (n := n) (d := d) (a := rank K j) c.mn
      (by have := (c.rank_down hs jH).2.1; push_cast at hj; unfold rank; omega) (by unfold rank; omega)
      (by have := (c.rank_down hs jH).2.2.2.1; unfold rank; omega)
    refine (c.bad_le hal hbl hθ star hj g1 g3 (Bad r m K a b F θ) fun σ hσ hbad => ?_).trans ?_
    · have cc : ((chain m d σ (rank K j) ∩ inside n m).card : ℝ) = K + j := by
        rw [chain_eq, (mem_slice.mp (smul_slice hσ hst)).2, cast]
      have hcut := le_cutoff c.sized c.shifted c.hdm c.hd0 hσ (j := j) (L := L) (r := r) (K := K) (by linarith) (by linarith)
      rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (j : ℝ) ≤ cutoff r m d K L F σ := by exact_mod_cast hcut.mpr h1
        rw [cc] at h2; exact le_trans (by linarith) (le_abs_self _)
      · have : (cutoff r m d K L F σ : ℝ) + 1 ≤ j := by exact_mod_cast not_le.mp fun h => h1 (hcut.mp h)
        rw [cc] at h2; exact le_trans (by linarith) (neg_le_abs _)
    · have w : weight n d m (rank K j) ≤ E * weight n d m K := by
        obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg j)
        have iH : (i : ℝ) * HH h m ≤ 1 := le_trans (by gcongr; omega) jH
        have gi := c.rank_down hs iH
        rw [hE]
        rcases abs_choice j with h | h
        · rw [show rank K j = K + i by unfold rank; omega]; exact gi.2.2.2.2.2.2.2
        · rw [show rank K j = K - i by unfold rank; omega]; exact gi.2.2.2.2.2.1
      calc _ ≤ E * weight n d m K * ((12 * ε₂ + B * κ ^ 2) * (S : ℝ) ^ 2 / θ ^ 2) := by gcongr
        _ = weight n d m K * (E * (12 * ε₂ + B * κ ^ 2) * (S : ℝ) ^ 2 / θ ^ 2) := by ring
        _ ≤ _ := by gcongr

end Last
