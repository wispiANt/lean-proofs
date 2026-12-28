module

public import FixedProof.LargeT.Stop
public import FixedProof.LargeT.Small

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m : ℕ} {ρ a b w : ℝ}

theorem iter (P : Par r c n t d ρ a b w) {s τ e : ℝ} (hs : 0 ≤ s) (hsr : s * r ≤ c / 4) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 8)
    (he : 0 < w - e) (hen : w + 2 * e ≤ n) (he0 : 0 ≤ e)
    (hloc : ∀ (m : ℕ) (S : Fin r → Finset (Finset ℕ)), Tm t m S → m ≤ n →
      (Om r n t d : ℝ) ≤ 2 * ∏ i, ((lift n d m (S i)).card : ℝ) → w - e ≤ m)
    (hsz : ∀ (m : ℕ) (S : Fin r → Finset (Finset ℕ)), Tm t (m+1) S → |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * e →
      (Om r n t d : ℝ) ≤ 2 * ∏ i, ((lift n d (m+1) (S i)).card : ℝ) → ∃ x, Sizes n d m b s τ S x)
    (O0 : (0:ℝ) < Om r n t d) (m : ℕ) : ∀ (φ Φ : ℝ) (S : Fin r → Finset (Finset ℕ)), Tm t m S → (m:ℝ) ≤ w + 2 * e →
    (Om r n t d : ℝ) ≤ Real.exp φ * ∏ i, ((lift n d m (S i)).card : ℝ) → φ + m * ((r + 1) * τ) ≤ Φ → 48 / c * Φ ≤ 1 →
    ∃ (m' : ℕ) (S' : Fin r → Finset (Finset ℕ)) (x : Fin r → ℝ) (φ' : ℝ), Tm t (m'+1) S' ∧ |((m' + 1 : ℕ) : ℝ) - w| ≤ 2 * e ∧
      0 ≤ φ' ∧ φ' ≤ Φ ∧ (Om r n t d : ℝ) ≤ Real.exp φ' * ∏ i, ((lift n d (m'+1) (S' i)).card : ℝ) ∧
      Sizes n d m' b s τ S' x ∧ (∃ k, c / 8 ≤ x k) ∧
      ∀ i, dd (lift n d m (S i)) (lift n d (m'+1) (S' i)) ≤ 48 / c * Φ * (lift n d m (S i)).card := by
  have r3 := P.r3
  have hr := P.r3'
  have c0 := P.c0; have c1 := P.c1
  have hC : 48 ≤ 48 / c := by rw [le_div_iff₀ c0]; linarith
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  induction m with
  | zero =>
    intro φ Φ S hS hm hO hφ hΦ
    have hφ2 : φ ≤ 1 / 2 := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at hφ
      by_contra h; push Not at h; nlinarith
    have hP : 0 ≤ ∏ i, ((lift n d 0 (S i)).card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have := hloc 0 S hS (Nat.zero_le _) (hO.trans (mul_le_mul_of_nonneg_right (exp_le_two hφ2) hP))
    rw [Nat.cast_zero] at this; linarith
  | succ m ih =>
    intro φ Φ S hS hm hO hφ hΦ
    have hmn : m + 1 ≤ n := by exact_mod_cast hm.trans hen
    have hmτ : 0 ≤ ((m + 1 : ℕ) : ℝ) * ((r + 1) * τ) := by positivity
    have hP : 0 ≤ ∏ i, ((lift n d (m+1) (S i)).card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have hφ0 : 0 ≤ φ := by
      by_contra h; push Not at h
      have h1 : Real.exp φ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h
      have h2 := (hS.rows (d := d) hmn).le'
      have h3 : Real.exp φ * ∏ i, ((lift n d (m+1) (S i)).card : ℝ) ≤ Real.exp φ * Om r n t d :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      nlinarith
    have hΦ0 : 0 ≤ Φ := by linarith
    have hφ2 : φ ≤ 1 / 2 := by nlinarith
    have hO2 := hO.trans (mul_le_mul_of_nonneg_right (exp_le_two hφ2) hP)
    have hlo := hloc (m+1) S hS hmn hO2
    have habs : |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * e := by rw [abs_le]; constructor <;> linarith
    obtain ⟨x, hx⟩ := hsz m S hS habs hO2
    obtain ⟨k, hk⟩ := Finite.exists_max x
    by_cases hX : c / 8 ≤ x k
    · refine ⟨m, S, x, φ, hS, habs, hφ0, by linarith, hO, hx, ⟨k, hX⟩, fun i => ?_⟩
      have : dd (lift n d (m+1) (S i)) (lift n d (m+1) (S i)) = 0 := by
        unfold dd; rw [sdiff_eq_empty_iff_subset.mpr Subset.rfl, card_empty, Nat.cast_zero, add_zero]
      rw [this]; positivity
    · push Not at hX
      obtain ⟨S', h1, h2, h3⟩ := one_step P hs hsr hτ hτ1 hS hx k rfl hX.le hk
      have hX0 := hx.x0 k
      obtain ⟨X, hXd⟩ : ∃ X, X = x k := ⟨_, rfl⟩
      rw [← hXd] at h2 h3 hX0 hX
      have hO' : (Om r n t d : ℝ) ≤ Real.exp (φ - c / 4 * X + r * τ) * ∏ i, ((lift n d m (S' i)).card : ℝ) := by
        calc _ ≤ _ := hO
          _ = Real.exp (φ - c / 4 * X + r * τ) *
              (Real.exp (c / 4 * X - r * τ) * ∏ i, ((lift n d (m+1) (S i)).card : ℝ)) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      have hcX : 0 ≤ c / 4 * X := by positivity
      push_cast at hφ hm
      obtain ⟨m', S'', x', φ', g1, g2, g3, g4, g5, g6, g7, g8⟩ := ih (φ - c / 4 * X + r * τ) (Φ - c / 4 * X - τ) S' h1
        (by linarith) hO' (by linarith) (by
          have : 48 / c * (Φ - c / 4 * X - τ) ≤ 48 / c * Φ := by gcongr; linarith
          linarith)
      refine ⟨m', S'', x', φ', g1, g2, g3, by linarith, g5, g6, g7, fun i => ?_⟩
      have h3 := h3 i
      have g8 := g8 i
      have h4 := card_le_dd (lift n d m (S' i)) (lift n d (m+1) (S i))
      rw [dd_comm] at h4
      have h5 := dd_tri (lift n d (m+1) (S i)) (lift n d m (S' i)) (lift n d (m'+1) (S'' i))
      have hN : (0:ℝ) ≤ (lift n d (m+1) (S i)).card := Nat.cast_nonneg _
      generalize ((lift n d (m+1) (S i)).card : ℝ) = N at *
      generalize ((lift n d m (S' i)).card : ℝ) = N' at *
      have hΦ' : 0 ≤ Φ - c / 4 * X - τ := by linarith
      have e1 : 48 / c * (Φ - c / 4 * X - τ) = 48 / c * Φ - 12 * X - 48 / c * τ := by field_simp; ring
      have e2 : 48 * τ ≤ 48 / c * τ := by gcongr
      have e3 : 0 ≤ 48 / c * (Φ - c / 4 * X - τ) := by positivity
      have e4 : 48 / c * (Φ - c / 4 * X - τ) * N' ≤ 48 / c * (Φ - c / 4 * X - τ) * (N + (6 * X + 2 * τ) * N) := by
        gcongr; linarith
      have e5 : 48 / c * (Φ - c / 4 * X - τ) * ((6 * X + 2 * τ) * N) ≤ 1 * ((6 * X + 2 * τ) * N) := by
        gcongr; rw [e1]; linarith
      have e6 : 48 / c * (Φ - c / 4 * X - τ) * N + 2 * ((6 * X + 2 * τ) * N) ≤ 48 / c * Φ * N := by
        rw [e1]
        have : 0 ≤ (48 / c * τ - 4 * τ) * N := by
          apply mul_nonneg _ hN; linarith
        linarith
      linarith

set_option maxHeartbeats 1600000 in
/-- **Proposition 11**, together with the cut of Lemma 8 -/
theorem stop (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ Sm fun ε => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ D : Fin r → Finset (Finset ℕ), Rows n t d D →
    (1 - ε) * (Om r n t d : ℝ) ≤ ∏ i, ((D i).card : ℝ) →
    ∃ m S, m + 1 ≤ n ∧ |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * ε * t ∧ Tm t (m+1) S ∧
      (1 - C * ε) * (Om r n t d : ℝ) ≤ ∏ i, ((lift n d (m+1) (S i)).card : ℝ) ∧
      (∀ i, dd (D i) (lift n d (m+1) (S i)) ≤ C * ε * (D i).card) ∧
      ∀ i, (((lift n d (m+1) (S i)).filter fun A => m ∈ A).card : ℝ) ≤ (a + C * ε) * (lift n d (m+1) (S i)).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨1, one_pos, Sm.pos.imp fun _ _ => ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩⟩
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C₄, h4⟩ : ∃ C₄ : ℝ, C₄ = 2 * (r + 1) + (1 / c + 1) * ((r + 1) * (2 / c + 1)) := ⟨_, rfl⟩
  obtain ⟨C₅, h5⟩ : ∃ C₅ : ℝ, C₅ = 18 / c + (2 / c + 1) := ⟨_, rfl⟩
  obtain ⟨C₆, h6⟩ : ∃ C₆ : ℝ, C₆ = 2 / c * ((2 * (r * C₅ / c) + 4 * C₄) / (c ^ 3 / 16) + 2 * C₅) := ⟨_, rfl⟩
  have p4 : 0 < C₄ := by rw [h4]; positivity
  have p5 : 0 < C₅ := by rw [h5]; positivity
  have p6 : 0 < C₆ := by rw [h6]; positivity
  refine ⟨C₄ + C₆ + ((2 * r + 3) + 2 * (48 / c * C₄)), by positivity, ?_⟩
  refine ((((((((Sm.pos.and (Sm.lin 1 (show 0 < c ^ 2 / 16 by positivity))).and
    (Sm.lin (10 * r) (show 0 < c ^ 2 / 8 by positivity))).and (Sm.lin (18 / c * r) (show 0 < c / 4 by positivity))).and
    (Sm.lin (2 / c + 1) (show (0:ℝ) < 1 / 8 by norm_num))).and (Sm.lin (48 / c * C₄) one_pos)).and
    (Sm.lin (r * C₅) (show 0 < c / 2 by positivity))).and
    (Sm.lin (2 * (r * C₅ / c) + 4 * C₄) (show 0 < c ^ 2 / 16 by positivity))).and
    (Sm.lin (2 * r + 3) (show (0:ℝ) < 1 / 4 by norm_num))).imp ?_
  rintro ε ⟨⟨⟨⟨⟨⟨⟨⟨hε, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩
  rw [one_mul] at e1
  have hcc : c ^ 2 ≤ c := by nlinarith
  obtain ⟨T₁, k1⟩ := cut r hc hε (by linarith) (by nlinarith)
  obtain ⟨T₂, k2⟩ := loc r hc hε (by linarith)
  obtain ⟨T₃, k3⟩ := sizes r hc hε e1 e2
  obtain ⟨T₄, k4⟩ := Om_pos r hc
  refine ⟨T₁ + T₂ + T₃ + T₄, fun n t d ρ a b w P ht D hD hO => ?_⟩
  obtain ⟨M, hMn, M1, M2, S, hS, hSO, hSD⟩ := k1 n t d ρ a b w P (by omega) D hD hO
  have O0 := k4 n t d ρ a b w P (by omega)
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have tw := P.tw
  have rM := P.room2 hε (by linarith) (v := M) M2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (2 / c + 1) * (ε / t) := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hεt : ε / t ≤ ε := div_le_self hε.le ht1
  have τ1 : τ ≤ (2 / c + 1) * ε := by rw [hτ]; gcongr
  have hεt4 : ε * t ≤ 1 / 4 * t := by gcongr; linarith
  have hPS : 0 ≤ ∏ i, ((lift n d M (S i)).card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hroom : w + 2 * (ε * t) ≤ n := by
    have g1 := P.nw; have g2 := P.tn
    have : ε * t ≤ c / 4 * n := by gcongr; linarith
    have : (0:ℝ) ≤ c * n := by positivity
    linarith
  have start : (Om r n t d : ℝ) ≤ Real.exp (2 * (r + 1) * ε) * ∏ i, ((lift n d M (S i)).card : ℝ) := by
    have q0 : 0 ≤ (r + 1) * ε := by positivity
    have g1 := one_sub_ge q0 (by linarith)
    have g2 : Real.exp (-(2 * (r + 1) * ε)) ≤ 1 - (r + 1) * ε :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans g1
    have g3 : Real.exp (2 * (r + 1) * ε) * Real.exp (-(2 * (r + 1) * ε)) = 1 := by rw [← Real.exp_add]; simp
    calc (Om r n t d : ℝ) = Real.exp (2 * (r + 1) * ε) * (Real.exp (-(2 * (r + 1) * ε)) * Om r n t d) := by
          rw [← mul_assoc, g3, one_mul]
      _ ≤ Real.exp (2 * (r + 1) * ε) * ((1 - (r + 1) * ε) * Om r n t d) := by gcongr
      _ ≤ _ := by gcongr
  have potential : 2 * (r + 1) * ε + M * ((r + 1) * τ) ≤ C₄ * ε := by
    have g1 : (M:ℝ) ≤ (1 / c + 1) * t := by
      have := P.wC
      have : t / c = 1 / c * t := by ring
      linarith
    have g2 : (M:ℝ) * ((r + 1) * τ) ≤ (1 / c + 1) * t * ((r + 1) * τ) := by gcongr
    have g3 : (1 / c + 1) * t * ((r + 1) * τ) = (1 / c + 1) * ((r + 1) * (2 / c + 1)) * ε := by rw [hτ]; field_simp
    rw [h4]; linarith
  obtain ⟨m, S', x, φ, g1, g2, g3, g4, g5, g6, ⟨k, g7⟩, g8⟩ := iter P (s := 18 / c * ε) (τ := τ) (e := ε * t) (by positivity)
    (by linarith) τ0 (by linarith) (by linarith) hroom (by positivity)
    (fun m S hS hmn hO => by
      obtain ⟨⟨A, hA, h1⟩, -⟩ := k2 n t d ρ a b w P (by omega) _ (hS.rows hmn) hO
      obtain ⟨j, h2, h3⟩ := hS.wit (fun i => A i ∩ range m) fun i => (mem_lift.mp (hA i)).2
      simp only [sz_trace h2] at h3
      have h4 := (abs_le.mp (h1 j (h2.trans hmn) h3)).1
      have : (j:ℝ) ≤ m := by exact_mod_cast h2
      linarith)
    (fun m S hS hm hO => by rw [hτ]; exact k3 n t d ρ a b w P (by omega) m (by rwa [mul_assoc]) S hS hO)
    O0 M (2 * (r + 1) * ε) (C₄ * ε) S hS (by linarith) start potential (by linarith)
  have hmn : m + 1 ≤ n := by
    have := (abs_le.mp g2).2
    exact_mod_cast (by linarith : ((m + 1 : ℕ) : ℝ) ≤ n)
  have hP' : 0 ≤ ∏ i, ((lift n d (m+1) (S' i)).card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have q0 : 0 ≤ (2 * r + 3) + 2 * (48 / c * C₄) := by positivity
  refine ⟨m, S', hmn, by rwa [mul_assoc], g1, ?_, fun i => ?_, fun i => ?_⟩
  · have h1 : Real.exp (-φ) * (Om r n t d : ℝ) ≤ ∏ i, ((lift n d (m+1) (S' i)).card : ℝ) := by
      calc _ ≤ Real.exp (-φ) * (Real.exp φ * ∏ i, ((lift n d (m+1) (S' i)).card : ℝ)) := by gcongr
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp
    refine le_trans (mul_le_mul_of_nonneg_right ?_ O0.le) h1
    have := Real.add_one_le_exp (-φ)
    have : 0 ≤ (C₆ + ((2 * r + 3) + 2 * (48 / c * C₄))) * ε := by positivity
    linarith
  · have h1 := hSD i
    have h2 := g8 i
    have h3 := card_le_dd (lift n d M (S i)) (D i)
    rw [dd_comm] at h3
    have hN : (0:ℝ) ≤ (D i).card := Nat.cast_nonneg _
    have h7 : (2 * r + 3) * ε * ((D i).card : ℝ) ≤ 1 * (D i).card := by gcongr; linarith
    have h8 : 48 / c * (C₄ * ε) * ((lift n d M (S i)).card : ℝ) ≤ 48 / c * (C₄ * ε) * (2 * (D i).card) := by
      gcongr; linarith
    have h9 := dd_tri (D i) (lift n d M (S i)) (lift n d (m+1) (S' i))
    have : 0 ≤ (C₄ + C₆) * ε * ((D i).card : ℝ) := by positivity
    linarith
  · have hσ : 18 / c * ε + τ ≤ C₅ * ε := by rw [h5]; linarith
    have hrσ : r * (18 / c * ε + τ) ≤ r * (C₅ * ε) := by gcongr
    have hκ : 2 * (r * (18 / c * ε + τ) / c) + 4 * φ ≤ (2 * (r * C₅ / c) + 4 * C₄) * ε := by
      have : r * (18 / c * ε + τ) / c ≤ r * (C₅ * ε) / c := by gcongr
      calc _ ≤ 2 * (r * (C₅ * ε) / c) + 4 * (C₄ * ε) := by gcongr
        _ = _ := by ring
    have h1 := stop_share P (s := 18 / c * ε) (τ := τ) (φ := φ) (by positivity) τ0 g3
      (by
        have : 1 ≤ 48 / c := by rw [le_div_iff₀ hc]; linarith
        have : 1 * (C₄ * ε) ≤ 48 / c * (C₄ * ε) := by gcongr
        linarith) (by linarith) (by linarith) (by omega) g1 g6 g5 k g7 i
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 : 2 / c * ((2 * (r * (18 / c * ε + τ) / c) + 4 * φ) / (c ^ 3 / 16) + 2 * (18 / c * ε + τ)) ≤ C₆ * ε := by
      calc _ ≤ 2 / c * ((2 * (r * C₅ / c) + 4 * C₄) * ε / (c ^ 3 / 16) + 2 * (C₅ * ε)) := by gcongr
        _ = _ := by rw [h6]; ring
    have : 0 ≤ (C₄ + ((2 * r + 3) + 2 * (48 / c * C₄))) * ε := by positivity
    linarith

end LargeT
