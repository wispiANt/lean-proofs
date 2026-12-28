module

public import FixedProof.LargeT.Sides

@[expose] public section

open Finset
namespace LargeT
variable {r n t d m K : ℕ} {c : ℝ}

/-- what a member of the family above the cap must look like, tested against `r - 1` copies of `G` -/
theorem alternatives (hr : 1 ≤ r) (hmn : m ≤ n) (hmK : m = t + r * K) {F : Finset (Finset ℕ)} (hF : Rows n t d (fun _ : Fin r => F))
    {A G : Finset ℕ} (hA : A ∈ F) (hG : G ∈ F) {j : ℕ} (hj : 1 ≤ j) (hAm : sz m A = K + j) (hGm : sz m G = K) :
    ∃ h, 1 ≤ h ∧ h ≤ n ∧ ((h ≤ m ∧ j + h ≤ (A ∩ Ico (m - h) m).card + (r - 1) * (G ∩ Ico (m - h) m).card) ∨
      (m + h ≤ n ∧ (A ∩ Ico m (m + h)).card + j + (r - 1) * (G ∩ Ico m (m + h)).card ≤ h)) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨J, hJ, hw⟩ := hF.2 (fun i => if i = 0 then A else G) fun i => by
    dsimp only; split
    · exact hA
    · exact hG
  rw [Fin.sum_univ_succ] at hw
  simp only [Fin.succ_ne_zero, ite_true, ite_false, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hw
  have e0 : (q + 1) * K = q * K + K := by ring
  rw [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge J m with h | h
  · refine ⟨m - J, by omega, by omega, Or.inl ⟨Nat.sub_le _ _, ?_⟩⟩
    have h1 := sz_add h.le A
    have h3 := sz_add h.le G
    rw [show m - (m - J) = J by omega]
    rw [hAm] at h1
    have h4 : q * K = q * sz J G + q * (G ∩ Ico J m).card := by rw [← mul_add, ← h3, hGm]
    omega
  · have h1 := sz_add h A
    have h3 := sz_add h G
    rw [hAm] at h1
    have h4 : q * sz J G = q * K + q * (G ∩ Ico m J).card := by rw [← mul_add, h3, hGm]
    refine ⟨J - m, by omega, by omega, Or.inr ⟨by omega, ?_⟩⟩
    rw [show m + (J - m) = J by omega]
    omega

theorem sum_sqrt {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) : ∃ S : ℝ, 0 < S ∧ ∀ N : ℕ,
    ∑ h ∈ Icc 1 N, C * √((h:ℝ) + 1) * Real.exp (-(κ * h)) ≤ S := by
  obtain ⟨S, hS, hs⟩ := sum_exp_le (show 0 < κ / 2 by positivity)
  refine ⟨C * (1 / (κ / 2) + 1) * S, by positivity, fun N => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs (Icc 1 N)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  calc _ ≤ C * ((1 / (κ / 2) + 1) * Real.exp (κ / 2 * h)) * Real.exp (-(κ * h)) := by
        have := sqrt_exp (show 0 < κ / 2 by positivity) h
        gcongr
    _ = C * (1 / (κ / 2) + 1) * Real.exp (κ / 2 * h + -(κ * h)) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; ring

set_option maxHeartbeats 800000 in
/-- **Proposition 17, Step 2** -/
theorem step2 (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hsig : ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w →
      1 - a + a * Real.exp ((2 + ξ) * (r * Real.log ρ)) ≤ Real.exp ((2 + ξ) * (r * Real.log ρ) * (1 - (r - 1) * a) - ξ) ∧
      1 - b + b * Real.exp (-((2 + ξ) * (r * Real.log ρ))) ≤
        Real.exp (-((2 + ξ) * (r * Real.log ρ) * (1 - (r - 1) * b)) - ξ)) :
    ∃ C : ℝ, 0 < C ∧ Sm fun κ => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ m K : ℕ, m = t + r * K → |(m:ℝ) - w| ≤ κ * t →
    ∀ F : Finset (Finset ℕ), Rows n t d (fun _ : Fin r => F) →
    ((layer n d m K).card : ℝ) ≤ 2 * ((layer n d m K).filter fun A => A ∈ F).card →
    ∀ j : ℕ, 1 ≤ j → (((layer n d m (K+j)).filter fun A => A ∈ F).card : ℝ) ≤
      C * Real.exp (-((1 + 3 / 4 * ξ) * (r * Real.log ρ) * j)) * (layer n d m K).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨1, one_pos, Sm.pos.imp fun _ _ => ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩⟩
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = r * Real.log (1 / c) := ⟨_, rfl⟩
  have L₁0 : 0 < L₁ := by
    rw [hL₁]; have := Real.log_pos (show 1 < 1 / c by rw [lt_div_iff₀ hc]; linarith); positivity
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, L₀ = Real.log (1 + c) := ⟨_, rfl⟩
  have L₀0 : 0 < L₀ := by rw [hL₀]; exact Real.log_pos (by linarith)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = 3 * L₁ := ⟨_, rfl⟩
  have Θ0 : 0 < Θ := by rw [hΘ]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp Θ + 1 / c + 2 * (r - 1) * Θ := ⟨_, rfl⟩
  have s0 : (0:ℝ) ≤ r - 1 := by linarith
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (ξ / 2 / M) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have εM : M * ε ≤ ξ / 2 := by
    have : ε ≤ ξ / 2 / M := by rw [hε]; exact min_le_right _ _
    rwa [le_div_iff₀ M0, mul_comm] at this
  have εin : (Real.exp Θ + 2 * (r - 1) * Θ) * ε ≤ ξ / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ε0.le) εM
    rw [hM]; have : 0 < 1 / c := by positivity
    linarith
  have εout : (1 / c + 2 * (r - 1) * Θ) * ε ≤ ξ / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ε0.le) εM
    rw [hM]; have := Real.exp_pos Θ
    linarith
  obtain ⟨C, hC, N₁, hT⟩ := layer_tail (show 0 < c / 2 by positivity)
  obtain ⟨H₀, N₂, hG⟩ := good_member (show 0 < c / 2 by positivity) ε0 ε1
  obtain ⟨S, hS, hs⟩ := sum_sqrt (show 0 < ξ / 2 by positivity) hC
  refine ⟨2 * S * Real.exp (Θ * (r - 1) * H₀), by positivity, ?_⟩
  refine ((((Sm.pos.and (Sm.lin 4 hc)).and (Sm.lin (4 / c) ε0)).and (Sm.lin (4 / c) (show 0 < c / 2 by positivity))).and
    ((Sm.lin (4 / c / c) (show (0:ℝ) < 1 / 4 by norm_num)).and (Sm.lin (8 * (4 / c / c)) (show 0 < ξ * L₀ / 4 by positivity)))).imp ?_
  rintro κ ⟨⟨⟨⟨hκ, k1⟩, k2⟩, k3⟩, k4, k5⟩
  refine ⟨⌈2 * ((N₁ + N₂ : ℕ) : ℝ) / c⌉₊, fun n t d ρ a b w P ht m K hmK hm F hF hhalf j hj => ?_⟩
  have ht0 : (0:ℝ) < t := by linarith [P.t1']
  have hN : ((N₁ + N₂ : ℕ) : ℝ) ≤ c / 2 * t := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr ht)
    rw [div_le_iff₀ hc] at this; linarith
  have hK := cap_of_m P hκ.le hmK hm
  obtain ⟨g1, g2, g3, -, g5, g6, g7⟩ := shares P hκ (by linarith) hm hK
  have ct : c / 2 * t ≤ t / 2 := by nlinarith
  have m0 : (0:ℝ) < m := by linarith
  have nm0 : (0:ℝ) < n - m := lt_of_lt_of_le (by positivity) g3
  have hNm : N₁ + N₂ ≤ m := by exact_mod_cast hN.trans (ct.trans g1)
  have hNn : m + (N₁ + N₂) ≤ n := by
    have : ((m + (N₁ + N₂) : ℕ) : ℝ) ≤ n := by push_cast at hN ⊢; linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = K / m := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((d:ℝ) - K) / (n - m) := ⟨_, rfl⟩
  rw [← hx] at g6; rw [← hy] at g7
  have g6' : |x - a| ≤ 4 / c * κ := g6.trans (by
    refine mul_le_mul_of_nonneg_right ?_ hκ.le; rw [le_div_iff₀ hc]; linarith)
  have xm : x * m = K := by rw [hx]; field_simp
  have ym : y * (n - m) = d - K := by rw [hy]; field_simp
  have alo := P.alo; have a1 : c ≤ 1 - a := (by linarith [P.a1]); have bc := P.bc; have bhi := P.bhi; have a0 := P.a0; have b0 := P.b0; have b1 := P.b1
  obtain ⟨x1, x2⟩ := abs_le.mp (g6'.trans k3)
  obtain ⟨y1, y2⟩ := abs_le.mp (g7.trans k3)
  have hKd : K ≤ d := by
    have : 0 ≤ y * (n - m) := mul_nonneg (by linarith) nm0.le
    rw [ym] at this; exact_mod_cast (by linarith : (K:ℝ) ≤ d)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (2 + ξ) * (r * Real.log ρ) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = r * Real.log ρ := ⟨_, rfl⟩
  have ρ1 := P.rho1
  have LL₀ : L₀ ≤ L := by
    have h1 : L₀ ≤ Real.log ρ := by rw [hL₀]; exact Real.log_le_log (by linarith) P.rlo
    rw [hL]; nlinarith
  have LL₁ : L ≤ L₁ := by
    rw [hL, hL₁]; exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) P.rhi) (by linarith)
  have L0 : 0 < L := by linarith
  have θ0 : 0 ≤ θ := by rw [hθ, ← hL]; positivity
  have θ1 : θ ≤ Θ := by rw [hθ, hΘ, ← hL]; exact mul_le_mul (by linarith) LL₁ L0.le (by norm_num)
  obtain ⟨s1, s2⟩ := hsig n t d ρ a b w P
  rw [← hθ] at s1 s2
  obtain ⟨L1, hT⟩ := hT n m d K x y (by omega) (by omega) hKd xm ym (by linarith) (by linarith) (by linarith) (by linarith)
  have hT := hT j
  obtain ⟨G, hGQ, hG⟩ := hG n m d K x y (by omega) (by omega) hKd xm ym (by linarith) (by linarith) (by linarith) (by linarith)
    _ (filter_subset _ _) hhalf
  obtain ⟨hGL, hGF⟩ := mem_filter.mp hGQ
  -- the odds
  have od : 0 ≤ y * (1 - x) / (x * (1 - y)) ∧ y * (1 - x) / (x * (1 - y)) ≤ Real.exp ((1 + ξ / 4) * L) := by
    have kc : ∀ u : ℝ, c ≤ u → 4 / c * κ ≤ 4 / c / c * κ * u := fun u hu => by
      have : 4 / c * κ = 4 / c / c * κ * c := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left hu (by positivity)
    obtain ⟨o1, o2⟩ := odds_near (e := 4 / c / c * κ) a0 (by linarith) b0 b1 (by positivity) k4 (g6'.trans (kc a alo)) (g6'.trans (kc _ a1))
      (g7.trans (kc b bc)) (g7.trans (kc _ (by linarith)))
    refine ⟨o1, o2.trans ?_⟩
    have hZ : b * (1 - a) / (a * (1 - b)) = Real.exp L := by
      have h1 : Real.exp L = ρ ^ r := by rw [hL, Real.exp_nat_mul, Real.exp_log (by linarith)]
      have h2 := P.ratio
      rw [h1, div_eq_iff (by have : 0 < 1 - b := by linarith
                             positivity)]
      linarith
    rw [hZ, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : ξ * L₀ ≤ ξ * L := by gcongr
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = y * (1 - x) / (x * (1 - y)) := ⟨_, rfl⟩
  rw [← hz] at od hT
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (layer n d m K).card := ⟨_, rfl⟩
  rw [← hW] at hT L1 ⊢
  classical
  set Q := (layer n d m (K+j)).filter fun A => A ∈ F with hQ
  let B1 : ℕ → Finset (Finset ℕ) := fun h => Q.filter fun A => h ≤ m ∧
    j + h * (1 - (r - 1) * (x + ε)) - (r - 1) * H₀ ≤ ((A ∩ Ico (m - h) m).card : ℝ)
  let B2 : ℕ → Finset (Finset ℕ) := fun h => Q.filter fun A => m + h ≤ n ∧
    ((A ∩ Ico m (m + h)).card : ℝ) ≤ -j + h * (1 - (r - 1) * (y - ε)) + (r - 1) * H₀
  obtain ⟨V, hV⟩ : ∃ V, V = Real.exp (Θ * (r - 1) * H₀) * Real.exp (-(θ * j)) * z ^ j * W := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; have := pow_nonneg od.1 j; positivity
  have θΘ : Real.exp (θ * (r - 1) * H₀) ≤ Real.exp (Θ * (r - 1) * H₀) := by
    apply Real.exp_le_exp.mpr; gcongr
  have fin : ∀ (h : ℕ) (X : ℝ), X ≤ Real.exp (θ * (r - 1) * H₀) * Real.exp (-(θ * j)) * Real.exp (-(ξ / 2 * h)) →
      ∀ q : ℝ, q ≤ C * √((h:ℝ) + 1) * X * z ^ j * W → q ≤ C * √((h:ℝ) + 1) * Real.exp (-(ξ / 2 * h)) * V := by
    intro h X hX q hq
    have hzj := pow_nonneg od.1 j
    calc q ≤ _ := hq
      _ ≤ C * √((h:ℝ) + 1) * (Real.exp (Θ * (r - 1) * H₀) * Real.exp (-(θ * j)) * Real.exp (-(ξ / 2 * h))) * z ^ j * W := by
          have h1 := hX.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right θΘ (Real.exp_pos (-(θ * j))).le)
            (Real.exp_pos (-(ξ / 2 * h))).le)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hzj) L1.le
      _ = _ := by rw [hV]; ring
  have b1 : ∀ h, ((B1 h).card : ℝ) ≤ C * √((h:ℝ) + 1) * Real.exp (-(ξ / 2 * h)) * V := fun h => by
    by_cases hh : h ≤ m
    swap
    · have : B1 h = ∅ := filter_false_of_mem fun A _ hA => hh hA.1
      rw [this, card_empty, Nat.cast_zero]; positivity
    have h1 := (hT h θ (θ * (j + h * (1 - (r - 1) * (x + ε)) - (r - 1) * H₀)) (B1 h) ((filter_subset _ _).trans (filter_subset _ _))).1 hh
      fun A hA => mul_le_mul_of_nonneg_left (mem_filter.mp hA).2.2 θ0
    refine fin h _ (side_in h j θ0 θ1 a0.le (by linarith) s0 s1 (g6'.trans k2) εin) _ (h1.trans (le_of_eq ?_))
    ring
  have b2 : ∀ h, ((B2 h).card : ℝ) ≤ C * √((h:ℝ) + 1) * Real.exp (-(ξ / 2 * h)) * V := fun h => by
    by_cases hh : m + h ≤ n
    swap
    · have : B2 h = ∅ := filter_false_of_mem fun A _ hA => hh hA.1
      rw [this, card_empty, Nat.cast_zero]; positivity
    have h1 := (hT h (-θ) (-θ * (-j + h * (1 - (r - 1) * (y - ε)) + (r - 1) * H₀)) (B2 h) ((filter_subset _ _).trans (filter_subset _ _))).2 hh
      fun A hA => mul_le_mul_of_nonpos_left (mem_filter.mp hA).2.2 (by linarith)
    refine fin h _ (side_out h j hc θ0 θ1 b0.le bhi (by linarith) (by linarith) s0 s2 (g7.trans k2) εout) _ (h1.trans (le_of_eq ?_))
    ring
  have cov : Q ⊆ (Icc 1 n).biUnion fun h => B1 h ∪ B2 h := by
    intro A hA
    obtain ⟨hAL, hAF⟩ := mem_filter.mp hA
    obtain ⟨h, h1, h2, h3⟩ := alternatives (by omega) (by omega) hmK hF hAF hGF hj (mem_layer.mp hAL).2 (mem_layer.mp hGL).2
    refine mem_biUnion.mpr ⟨h, mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
    obtain ⟨G1, G2⟩ := hG h
    have rc : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine mem_union_left _ (mem_filter.mpr ⟨hA, h3, ?_⟩)
      have h5 : (j:ℝ) + h ≤ (A ∩ Ico (m - h) m).card + ((r - 1 : ℕ) : ℝ) * (G ∩ Ico (m - h) m).card := by exact_mod_cast h4
      rw [rc] at h5
      have := mul_le_mul_of_nonneg_left (G1 h3) s0
      linarith
    · refine mem_union_right _ (mem_filter.mpr ⟨hA, h3, ?_⟩)
      have h5 : ((A ∩ Ico m (m + h)).card : ℝ) + j + ((r - 1 : ℕ) : ℝ) * (G ∩ Ico m (m + h)).card ≤ h := by exact_mod_cast h4
      rw [rc] at h5
      have := mul_le_mul_of_nonneg_left (G2 h3) s0
      linarith
  have tot : (Q.card : ℝ) ≤ 2 * S * V := by
    calc (Q.card : ℝ) ≤ ∑ h ∈ Icc 1 n, ((B1 h ∪ B2 h).card : ℝ) := by
          rw [← Nat.cast_sum]; exact Nat.cast_le.mpr ((card_le_card cov).trans card_biUnion_le)
      _ ≤ ∑ h ∈ Icc 1 n, C * √((h:ℝ) + 1) * Real.exp (-(ξ / 2 * h)) * (2 * V) := by
          refine sum_le_sum fun h _ => ?_
          have : ((B1 h ∪ B2 h).card : ℝ) ≤ (B1 h).card + (B2 h).card := by exact_mod_cast card_union_le _ _
          linarith [b1 h, b2 h]
      _ ≤ S * (2 * V) := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs n) (by linarith)
      _ = _ := by ring
  refine tot.trans ?_
  have hzj : z ^ j ≤ Real.exp (j * ((1 + ξ / 4) * L)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ od.1 od.2 j
  calc 2 * S * V = 2 * S * Real.exp (Θ * (r - 1) * H₀) * (Real.exp (-(θ * j)) * z ^ j) * W := by rw [hV]; ring
    _ ≤ 2 * S * Real.exp (Θ * (r - 1) * H₀) * (Real.exp (-(θ * j)) * Real.exp (j * ((1 + ξ / 4) * L))) * W := by gcongr
    _ = _ := by
        rw [← Real.exp_add, hθ, ← hL]; congr 3; ring

end LargeT
