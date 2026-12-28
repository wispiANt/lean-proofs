module

public import FixedProof.Last.Predict
public import FixedProof.Last.Affine
public import FixedProof.Last.Moments

@[expose] public section

/-! Lemma 30. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem vfac_near {M a : ℕ} (ha : a ≤ M) (hM : 1 < M) {q θ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (h : |(a : ℝ) / M - q| ≤ θ) :
    |vfac M a - q * (1 - q)| ≤ θ + 1 / (M - 1) := by
  have M1 : (1 : ℝ) < M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M - 1 := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (a : ℝ) / M := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; exact_mod_cast ha
  have e : vfac M a = x * (1 - x) + x * (1 - x) * (1 / (M - 1)) := by
    rw [hx]; unfold vfac; field_simp; ring
  rw [← hx] at h
  have k1 : |x * (1 - x) - q * (1 - q)| ≤ θ := by
    rw [show x * (1 - x) - q * (1 - q) = (x - q) * (1 - x - q) by ring, abs_mul]
    have : |1 - x - q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) this).trans h
  have k2 : |x * (1 - x) * (1 / (M - 1))| ≤ 1 / ((M : ℝ) - 1) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg x0 (by linarith)) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  rw [e, show x * (1 - x) + x * (1 - x) * (1 / (M - 1)) - q * (1 - q) = (x * (1 - x) - q * (1 - q)) + x * (1 - x) * (1 / (M - 1)) by ring]
  exact (abs_add_le _ _).trans (add_le_add k1 k2)

theorem vfac_le {M a : ℕ} (hM : 1 < M) : vfac M a ≤ (a : ℝ) / (M - 1) := by
  have M1 : (1 : ℝ) < M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M - 1 := by linarith
  unfold vfac
  rw [div_le_div_iff₀ (by positivity) M0]
  have : (0 : ℝ) ≤ a := by positivity
  nlinarith [mul_nonneg (mul_nonneg this this) M0.le]

namespace Cut

/-- the shares of the bases and of the set of rank `K` on the two sides -/
theorem shares (c : Cut r n t u d m K h η F) (hη : η ≤ 1 / 100) :
    1 < m ∧ 1 < n - m ∧ 1 / ((m : ℝ) - 1) ≤ 4 * η ∧ 1 / (((n - m : ℕ) : ℝ) - 1) ≤ 4 * η ∧ |(K : ℝ) / m - 1 / r| ≤ 2 * η ∧
    |((d - K : ℕ) : ℝ) / (n - m : ℕ) - 1 / r| ≤ 2 * η ∧ |((((n - m) / r : ℕ)) : ℝ) / (n - m : ℕ) - 1 / r| ≤ 4 * η ∧
    (((d - K - (n - m) / r : ℕ)) : ℝ) / (((n - m : ℕ) : ℝ) - 1) ≤ 16 * η := by
  have r3 := c.r3; have r0 : (0 : ℝ) < r := by linarith
  have η0 := c.η0; have hr := c.hr; have hmn := c.mn; have hh := c.hh; have hhη := c.hhη
  have m1 : 1 ≤ η * (η * m) := c.large.trans (by gcongr)
  have m2 : 100 ≤ η * m := by nlinarith
  have m3 : (10000 : ℝ) ≤ m := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = n - m := ⟨_, rfl⟩
  have hNR : (N : ℝ) = n - m := by rw [hN, Nat.cast_sub hmn]
  have N1 : 99 / 100 * (m : ℝ) ≤ N := by
    rw [hNR]; refine le_trans ?_ c.hN; gcongr; linarith
  have mp : (0 : ℝ) < m := by linarith
  have Np : (0 : ℝ) < N := by linarith
  rw [← hN]
  have N2 : 99 ≤ η * N := by nlinarith
  have tm := (abs_le.mp c.tm).2
  have tN := (abs_le.mp c.tN).2
  rw [← hNR] at tN
  have η1 : η * (r * h) ≤ 1 * (r * η) := by gcongr; linarith
  have rh : r * h ≤ r * η := by gcongr
  have T1 : (t : ℝ) / m ≤ 2 * (r * η) := by linarith
  have T2 : ((t : ℝ) + u) / N ≤ 2 * (r * η) := by linarith
  have hKd := c.hKd
  have eK : (K : ℝ) / m - 1 / r = -(t / m / r) := by
    have : (m : ℝ) = t + r * K := by exact_mod_cast c.hm
    have : (K : ℝ) = (m - t) / r := by rw [this]; field_simp; ring
    rw [this]; field_simp; ring
  have eD : ((d - K : ℕ) : ℝ) / N - 1 / r = (t + u) / N / r := by
    have h1 : (m : ℝ) = t + r * K := by exact_mod_cast c.hm
    have h2 : (u : ℝ) + n = r * d := by exact_mod_cast c.hu
    have : ((d - K : ℕ) : ℝ) = (N + (t + u)) / r := by
      rw [Nat.cast_sub hKd, eq_div_iff r0.ne', hNR]; linarith
    rw [this]; field_simp; ring
  have f1 : ((N / r : ℕ) : ℝ) ≤ N / r := Nat.cast_div_le
  have f2 : (N : ℝ) / r ≤ (N / r : ℕ) + 1 := by
    rw [div_le_iff₀ r0]
    have h1 := Nat.div_add_mod N r
    have h2 := Nat.mod_lt N (by omega : 0 < r)
    have : N ≤ (N / r + 1) * r := by rw [add_mul, one_mul, mul_comm (N / r) r]; omega
    exact_mod_cast this
  have q1 : 1 / (N : ℝ) ≤ η := by rw [div_le_iff₀ Np]; linarith
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) < m), by exact_mod_cast (by linarith : (1 : ℝ) < N), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith
  · rw [eK, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ r0]; linarith
  · rw [eD, abs_of_nonneg (by positivity), div_le_iff₀ r0]; linarith
  · have e : ((N / r : ℕ) : ℝ) / N - 1 / r = -((N / r - (N / r : ℕ)) / N) := by field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) Np.le)]
    calc _ ≤ 1 / (N : ℝ) := by gcongr; linarith
      _ ≤ _ := by linarith
  · have g1 : ((d - K - N / r : ℕ) : ℝ) ≤ 3 * η * N := by
      have : ((d - K : ℕ) : ℝ) ≤ N / r + 2 * η * N := by
        have : ((d - K : ℕ) : ℝ) = N / r + (t + u) / N / r * N := by rw [← eD]; field_simp; ring
        rw [this]
        have : ((t : ℝ) + u) / N / r ≤ 2 * η := by rw [div_le_iff₀ r0]; linarith
        gcongr
      rcases le_total (N / r) (d - K) with h | h
      · rw [Nat.cast_sub h]; linarith
      · rw [Nat.sub_eq_zero_of_le h]; push_cast; positivity
    rw [div_le_iff₀ (by linarith)]
    nlinarith

end Cut

theorem v_ge (hr : 3 ≤ r) : 0 < v r := by
  have : (3 : ℝ) ≤ r := by exact_mod_cast hr
  unfold v
  have : 1 / (r : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact mul_pos (by positivity) (by linarith)

set_option maxHeartbeats 1000000 in
/-- **Lemma 30.** The cutoff `T_L` is close to `Z = Σ_{x ∈ X₀} c_x`, where `X₀` is the member of rank `K` of the chain and `c` is the
coefficient vector of the projection of `T_L` on the centred linear functions of `X₀`. The vector `c` is nondecreasing on each side. -/
theorem Cut.predict (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ ε : ℝ, 0 < ε →
    ∃ (D₀ : ℕ) (η₀ : ℝ), 1 ≤ D₀ ∧ 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ →
      ∀ L : ℕ, D₀ * transition r m d K F δ₀ ≤ L → (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ A →
        ∀ c : Fin n → ℝ, c = proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K) →
          Centred m c ∧ MonoSides m c ∧ normSq c ≤ C * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
          avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ ε * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
          avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) ^ 2 ≤ ε * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
          |avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) - v r * normSq c| ≤ ε * (transition r m d K F δ₀ : ℝ) ^ 2 := by
  obtain ⟨δa, a0, Ha⟩ := Cut.affine hr
  obtain ⟨δb, b0, Hb⟩ := Cut.moments hr
  obtain ⟨δc, c0, Hc⟩ := Cut.tails_poly hr
  refine ⟨min δa (min δb δc), by positivity, fun A hA => ?_⟩
  obtain ⟨C₂, C20, M2⟩ := Hb A hA 1
  obtain ⟨C₄, C40, M4⟩ := Hb A hA 3
  obtain ⟨_, _, Tl⟩ := Hc 1 le_rfl 0
  have v0 := v_ge hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = v r / 2 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = (2 * C₂ + 2) / ρ := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, C0, fun δ₀ δ0 hδ ε ε0 => ?_⟩
  have da : δ₀ ≤ δa := hδ.trans (min_le_left _ _)
  have db : δ₀ ≤ δb := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dc : δ₀ ≤ δc := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε₂, h2⟩ : ∃ ε₂, ε₂ = min (min ε 1) (ε ^ 2 / (4 * (6 * C₂ + 4))) := ⟨_, rfl⟩
  have e20 : 0 < ε₂ := by rw [h2]; positivity
  have e2a : ε₂ ≤ ε := by rw [h2]; exact (min_le_left _ _).trans (min_le_left _ _)
  have e2b : ε₂ ≤ 1 := by rw [h2]; exact (min_le_left _ _).trans (min_le_right _ _)
  have e2c : √(ε₂ * (6 * C₂ + 4)) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ ε ^ 2 / (4 * (6 * C₂ + 4)) * (6 * C₂ + 4) := by gcongr; rw [h2]; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  obtain ⟨ε₁, h1⟩ : ∃ ε₁, ε₁ = ε₂ / (24 * C₂ + 108) := ⟨_, rfl⟩
  have e10 : 0 < ε₁ := by rw [h1]; positivity
  have e11 : ε₁ * (24 * C₂ + 108) = ε₂ := by rw [h1]; field_simp
  have e12 : ε₁ ≤ 1 := by nlinarith
  obtain ⟨Da, _, Ha⟩ := Ha δ₀ δ0 da ε₁ e10
  obtain ⟨D, hD⟩ : ∃ D, D = max Da (⌈C₄ / ε₁⌉₊ + 1) := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [hD]; exact le_max_of_le_right (by omega)
  have D2 : C₄ / ε₁ ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (hD ▸ le_max_right _ _))
  obtain ⟨ηa, ηa0, Ha⟩ := Ha D (hD ▸ le_max_left _ _)
  obtain ⟨_, ηb, _, ηb0, M2⟩ := M2 δ₀ δ0 db
  obtain ⟨_, ηc, _, ηc0, M4⟩ := M4 δ₀ δ0 db
  obtain ⟨ηd, ηd0, Tl⟩ := Tl δ₀ 1 δ0 dc one_pos le_rfl
  refine ⟨D, min (min (min ηa ηb) (min ηc ηd)) (min (min (1 / 100) (ρ / 8)) (min (ε / (16 * C)) (ε₁ * ρ / 16))), D1, by positivity,
    fun {n t u d m K h η F} c hle L hL hLH p hp => ?_⟩
  have l1 := hle.trans (min_le_left _ _); have l2 := hle.trans (min_le_right _ _)
  have x1 := l1.trans (min_le_left _ _); have x2 := l1.trans (min_le_right _ _)
  have x3 := l2.trans (min_le_left _ _); have x4 := l2.trans (min_le_right _ _)
  have y1 := x1.trans (min_le_left _ _); have y2 := x1.trans (min_le_right _ _)
  have y3 := x2.trans (min_le_left _ _); have y4 := x2.trans (min_le_right _ _)
  have y5 := x3.trans (min_le_left _ _); have y6 := x3.trans (min_le_right _ _)
  have y7 := x4.trans (min_le_left _ _); have y8 := x4.trans (min_le_right _ _)
  have S1 : 1 ≤ transition r m d K F δ₀ := (Tl c y4).2.1
  obtain ⟨a, c₁, c₂, H1, H2⟩ := Ha c y1
  set S := transition r m d K F δ₀
  have hSL : S ≤ L := (Nat.le_mul_of_pos_left _ D1).trans hL
  have m2 := (M2 c y2 L hSL hLH).1
  have m4 := (M4 c y3 L hSL hLH).1
  norm_num at m2 m4
  have S1' : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have D1' : (1 : ℝ) ≤ D := by exact_mod_cast D1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := c.shares y5
  have hKd := c.hKd; have hm := c.hm; have hmn := c.mn; have hdm := c.hdm
  have rK : K ≤ r * K := Nat.le_mul_of_pos_left _ (by omega)
  have hη0 := c.η0
  -- the parts of the set of rank `K`
  obtain ⟨X, hX⟩ : ∃ X, X = start n m d K := ⟨_, rfl⟩
  have XI : X ∩ inside n m = seg n 0 K := by
    ext x; rw [hX, mem_inter, mem_start, mem_inside, mem_seg]; omega
  have XJ : X \ inside n m = seg n m (m + (d - K)) := by
    ext x; rw [hX, mem_sdiff, mem_start, mem_inside, mem_seg]; omega
  obtain ⟨f, hf⟩ : ∃ f, f = (n - m) / r := ⟨_, rfl⟩
  rw [← hf] at H1 g7 g8
  have fe : f ≤ d - K := by
    rw [hf]; refine Nat.div_le_of_le_mul ?_
    have := c.hu; rw [Nat.mul_sub]; omega
  have dn : d - K ≤ n - m := by omega
  have cXI : (X ∩ inside n m).card = K := by rw [XI, card_seg'' (by omega)]; omega
  have cXJ : (X \ inside n m).card = d - K := by rw [XJ, card_seg'' (by omega)]; omega
  have cV : (seg n m (m + f)).card = f := by rw [card_seg'' (by omega)]; omega
  have hV : seg n m (m + f) ⊆ X \ inside n m := by
    rw [XJ]; intro x hx; rw [mem_seg] at hx ⊢; omega
  have cW : ((X \ inside n m) \ seg n m (m + f)).card = d - K - f := by rw [card_sdiff_of_subset hV, cXJ, cV]
  have r3 := c.r3
  have q0 : 0 ≤ 1 / (r : ℝ) := by positivity
  have q1 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have v1 : |vfac m K - v r| ≤ 8 * η := (vfac_near (by omega) g1 q0 q1 g5).trans (by linarith)
  have v2 : |vfac (n - m) (d - K) - v r| ≤ 8 * η := (vfac_near dn g2 q0 q1 g6).trans (by linarith)
  have v3 : |vfac (n - m) f - v r| ≤ 8 * η := (vfac_near (fe.trans dn) g2 q0 q1 g7).trans (by linarith)
  have v4 : vfac (n - m) (d - K - f) ≤ ε₁ * ρ := (vfac_le g2).trans (g8.trans (by linarith))
  have e8 : 8 * η ≤ ρ := by linarith
  have w1 : ρ ≤ vfac m K := by have := (abs_le.mp v1).1; linarith
  have w2 : ρ ≤ vfac (n - m) (d - K) := by have := (abs_le.mp v2).1; linarith
  have w3 : ρ ≤ vfac (n - m) f := by have := (abs_le.mp v3).1; linarith
  -- the change of `L`
  have H3 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - cutoff r m d K (D * S) F σ) ^ 2) ≤ ε₁ * (S : ℝ) ^ 2 := by
    have DS : (0 : ℝ) < ((D * S : ℕ) : ℝ) ^ 2 := by push_cast; positivity
    refine le_of_mul_le_mul_right ?_ DS
    rw [mul_comm, ← avg_mul]
    refine (avg_mono fun σ hσ => ?_).trans (m4.trans ?_)
    · have := clip_diff c.sized c.shifted c.hdm c.hd0 hr (K := K) (Nat.mul_pos D1 S1) hL hσ
      rw [mul_comm]; exact this
    · rw [div_le_iff₀ e10] at D2
      push_cast
      have : C₄ ≤ ε₁ * D ^ 2 := by nlinarith
      calc _ ≤ ε₁ * (D : ℝ) ^ 2 * (S : ℝ) ^ 4 := by gcongr
        _ = _ := by ring
  have m2' : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) ≤ C₂ * (S : ℝ) ^ 2 := m2
  obtain ⟨e, ce, he⟩ := transfer (A := X) g1 g2 hV (T := fun σ => (cutoff r m d K L F σ : ℝ)) (T₁ := fun σ => (cutoff r m d K (D * S) F σ : ℝ))
    (ε := ε₁) (C := C₂) (Q := (S : ℝ) ^ 2) (ρ := ρ) (a := a) (c := c₁) (c' := c₂) (by positivity) e10.le e12 C20.le ρ0
    (by rw [XI]; exact H1) H2 H3 m2' (by rw [cV]; exact w3) (by rw [cW]; exact v4) (by rw [cXI]; exact ρ0.le.trans w1)
  rw [e11] at he
  rw [← hX] at hp
  have opt := (proj_opt (T := fun σ => (cutoff r m d K L F σ : ℝ)) (A := X) g1 g2 (by rw [cXI]; exact (ρ0.trans_le w1).ne')
    (by rw [cXJ]; exact (ρ0.trans_le w2).ne') ce).trans he
  obtain ⟨b1, b2, b3⟩ := proj_bounds (A := X) g1 g2 (ε := ε₂) (θ := 8 * η) (C := C₂) (Q := (S : ℝ) ^ 2) (ρ := ρ) (w := v r) (by positivity) e20.le e2b ρ0
    (by rw [cXI]; exact w1) (by rw [cXJ]; exact w2) (by rw [cXI]; exact v1) (by rw [cXJ]; exact v2) m2' opt
  rw [← hp] at opt b1 b3
  rw [← hC] at b1
  have S2 : (0 : ℝ) ≤ (S : ℝ) ^ 2 := by positivity
  refine ⟨hp ▸ proj_centred (by omega) (by omega), hp ▸ proj_mono (by rw [cXI]; exact ρ0.le.trans w1) (by rw [cXJ]; exact ρ0.le.trans w2) ?_,
    b1, ?_, b2.trans (by gcongr), b3.trans ?_⟩
  · intro σ hσ x y hxy hs hx hy
    rw [hX] at hx hy
    exact_mod_cast cutoff_swap c.shifted L hσ hxy hs hx hy
  · simp only [chain_eq, ← hX]; exact opt.trans (by gcongr)
  · have : 8 * η * normSq p ≤ ε / 2 * (S : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at y7
      calc _ ≤ 8 * η * (C * (S : ℝ) ^ 2) := by gcongr
        _ = (η * (16 * C)) / 2 * (S : ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ ε / 2 * (S : ℝ) ^ 2 + ε / 2 * (S : ℝ) ^ 2 := add_le_add (by gcongr) this
      _ = _ := by ring

end Last
