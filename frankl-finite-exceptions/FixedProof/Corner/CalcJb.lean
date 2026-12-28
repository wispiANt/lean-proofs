module

public import FixedProof.Corner.CalcJ

@[expose] public section

/-! `J_facts` and `B_raise`. -/
open Finset
namespace Corner

theorem dj_of {r : ℕ} {P : Dat r} (h0 : 0 < P.ep) {D : ℝ} (h : (P.d:ℝ) ≤ D) (h1 : D ≤ P.d + P.ep * P.t) : DJ P D :=
  ⟨h, h1.trans (by have := mul_nonneg h0.le (Nat.cast_nonneg (α := ℝ) P.t); linarith)⟩

set_option maxHeartbeats 1000000 in
theorem J_facts (r : ℕ) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ Ev r fun P =>
    |(P.J P.d : ℝ) - P.w| ≤ C * (P.w * P.h + 1 / P.h) ∧
    ∀ D : ℝ, P.d ≤ D → D ≤ P.d + P.ep * P.t → 1 ≤ P.J D ∧ P.J D ≤ P.J P.d ∧ ∀ s, P.Win s D →
      (0 ≤ P.g s D ↔ s + 1 ≤ P.J D) ∧
      (P.J D + 2 ≤ s + 1 → c * P.h * ((s : ℝ) + 1 - P.J D) / P.w ≤ P.G s D ∧
        P.G s D ≤ C * P.h * ((s : ℝ) + 1 - P.J D) / P.w) ∧
      (P.J D < s + 1 → 0 ≤ P.G s D ∧ P.G s D ≤ C * P.h * ((s : ℝ) + 1 - P.J D) / P.w ∧
        0 ≤ P.B (s + 1) D - P.x (s + 1) ∧ P.B (s + 1) D - P.x (s + 1) ≤ C * P.h * ((s : ℝ) + 1 - P.J D) ^ 2 / P.w) := by
  obtain ⟨C₀, K, E, -, -, hE, H⟩ := fac_turn r
  refine ⟨1 / 64, 16 * E + 6 * r + 10, by norm_num, by have := Nat.cast_nonneg (α := ℝ) r; linarith, (H (1 / 2000) (by norm_num)).imp fun P hP => ?_⟩
  obtain ⟨F, et, T⟩ := hP
  have hδ : (1:ℝ) / 2000 ≤ 1 / 2000 := le_rfl
  have ew := F.ew hδ; have w0 := F.w0; have e0 := F.e0; have h0 := F.h0; have r3 := F.r3; have θ0 := F.θ0
  have r0 : (0:ℝ) < r := by linarith
  have ep0 := F.B.p0
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have dd : DJ P P.d := dj_of ep0 le_rfl (by have := mul_nonneg ep0.le t0; linarith)
  have hJ := T _ dd
  have rθ : 0 < r * (P.h / P.w) := by positivity
  constructor
  · -- position of the turn
    set s0 := ⌊P.w⌋₊ with hs0
    have a := Nat.floor_le w0.le; have b := Nat.lt_floor_add_one P.w
    rw [← hs0] at a b
    have W0 : P.Win s0 P.d := F.dj_win hδ dd (by rw [abs_le]; constructor <;> linarith)
    have g0 := abs_le.1 (F.g0 s0 (by rw [abs_le]; constructor <;> linarith))
    set J := P.J P.d
    have conv : ∀ k : ℝ, k * (r * (P.h / P.w) / 16) ≤ E * P.h ^ 2 → k ≤ 16 * E * (P.w * P.h) := fun k hk => by
      have e : k * (r * (P.h / P.w) / 16) = (k * r / 16) * (P.h / P.w) := by ring
      have e2 : E * P.h ^ 2 = E * (P.w * P.h) * (P.h / P.w) := by field_simp
      rw [e, e2] at hk
      have := le_of_mul_le_mul_right hk θ0
      have wh : 0 ≤ E * (P.w * P.h) := by positivity
      by_cases hk0 : 0 ≤ k
      · nlinarith
      · linarith
    have h1h : 1 ≤ 1 / P.h := by rw [le_div_iff₀ h0]; linarith [(F.wf (F.win0 hδ W0)).sm.h1]
    have wh : 0 ≤ P.w * P.h := by positivity
    have fin : |(J:ℝ) - P.w| ≤ 16 * E * (P.w * P.h) + 2 := by
      rcases le_or_gt J s0 with h | h
      · obtain ⟨k, hk⟩ : ∃ k, s0 = J + k := ⟨s0 - J, by omega⟩
        have m := (F.gmono hδ (F.jw0 hδ dd hJ) k (by rw [← hk]; exact W0)).1
        rw [← hk] at m
        have := conv k (by linarith [hJ.neg])
        have hk' : (s0:ℝ) = J + k := by rw [hk]; push_cast; ring
        have kp : (0:ℝ) ≤ k := Nat.cast_nonneg k
        rw [abs_le]; constructor <;> linarith
      · obtain ⟨k, hk⟩ : ∃ k, J - 1 = s0 + k := ⟨J - 1 - s0, by omega⟩
        have m := (F.gmono hδ W0 k (by rw [← hk]; exact F.jw1 hδ dd hJ)).1
        rw [← hk] at m
        have := conv k (by linarith [hJ.pos])
        have hk' : (J:ℝ) = s0 + k + 1 := by have : J = s0 + k + 1 := by omega
                                            rw [this]; push_cast; ring
        have kp : (0:ℝ) ≤ k := Nat.cast_nonneg k
        rw [abs_le]; constructor <;> linarith
    refine fin.trans ?_
    have x1 : 0 ≤ (6 * r + 10) * (P.w * P.h) := by positivity
    have x2 : 10 * 1 ≤ (16 * E + 6 * r + 10) * (1 / P.h) := by gcongr; linarith
    linarith
  intro D hD0 hD1
  have dD := dj_of ep0 hD0 hD1
  have hJD := T D dD
  set J := P.J D with hJd
  have mono : J ≤ P.J P.d := by
    have W1 := F.jw1 hδ dD hJD
    have W1' : P.Win (J - 1) P.d := F.dj_win hδ dd W1.1
    have := (F.gD hδ W1' W1 hD0).1
    have := (F.g_iff hδ dd hJ W1').1 (by linarith [hJD.pos])
    have := hJD.j1; omega
  refine ⟨hJD.j1, mono, fun s hs => ⟨F.g_iff hδ dD hJD hs, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, s = J + k := ⟨s - J, by omega⟩
    obtain ⟨g1, g2, g3, -⟩ := F.G_above hδ dD hJD k hs
    have g3 := g3 (by omega)
    have kp : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have e : ((J + k : ℕ) : ℝ) + 1 - J = k + 1 := by push_cast; ring
    have q : 0 ≤ P.h / P.w * (k + 1) := by positivity
    have q2 := mul_le_mul_of_nonneg_right r3 q
    have q3 := mul_nonneg (by linarith : 0 ≤ E) q
    rw [e]
    constructor
    · calc _ = P.h / P.w * (k + 1) / 64 := by ring
        _ ≤ _ := by linarith
    · calc _ ≤ _ := g2
        _ ≤ (16 * E + 6 * r + 10) * (P.h / P.w * (k + 1)) := by linarith
        _ = _ := by ring
  · obtain ⟨k, rfl⟩ : ∃ k, s = J + k := ⟨s - J, by omega⟩
    obtain ⟨g1, g2, -, -⟩ := F.G_above hδ dD hJD k hs
    obtain ⟨y0, y1, -⟩ := F.env hδ dD hJD (k + 1) (Or.inr (by simpa using hs))
    have kp : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have e : ((J + k : ℕ) : ℝ) + 1 - J = k + 1 := by push_cast; ring
    have q : 0 ≤ P.h / P.w * (k + 1) := by positivity
    have q3 := mul_nonneg (by linarith : 0 ≤ E) q
    have q4 : 0 ≤ P.h / P.w * (k + 1) ^ 2 := by positivity
    have q5 := mul_nonneg (by linarith : 0 ≤ 16 * E + 6 * r) q4
    rw [e]
    refine ⟨g1.le, ?_, y0, ?_⟩
    · calc _ ≤ _ := g2
        _ ≤ (16 * E + 6 * r + 10) * (P.h / P.w * (k + 1)) := by linarith
        _ = _ := by ring
    · push_cast at y1
      calc _ ≤ _ := y1
        _ ≤ (16 * E + 6 * r + 10) * (P.h / P.w * (k + 1) ^ 2) := by linarith
        _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem B_raise (r : ℕ) : ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ Ev r fun P => ∀ κ' p D : ℝ, 0 ≤ κ' → κ' ≤ κ → 0 ≤ p → p ≤ 2 →
    P.d ≤ D → D ≤ P.d + P.ep * P.t → ∀ s, P.Win s D →
    r * |P.B s (D + κ' * P.h * p) - P.B s D| ≤ C * κ' * p * P.G s D := by
  obtain ⟨C₀, K, E, -, -, hE, H⟩ := fac_turn r
  refine ⟨1 / 200, 256, by norm_num, by norm_num, (H (1 / 2000) (by norm_num)).imp fun P hP => ?_⟩
  obtain ⟨F, et, T⟩ := hP
  intro κ' p D hκ hκ1 hp hp2 hD0 hD1 s hs
  have hδ : (1:ℝ) / 2000 ≤ 1 / 2000 := le_rfl
  have ew := F.ew hδ; have w0 := F.w0; have e0 := F.e0; have h0 := F.h0; have r3 := F.r3; have θ0 := F.θ0
  have r0 : (0:ℝ) < r := by linarith
  have ep0 := F.B.p0
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have dD := dj_of ep0 hD0 hD1
  have rθ : 0 < r * (P.h / P.w) := by positivity
  have sm := (F.wf (F.win0 hδ hs)).sm
  set Δ := κ' * P.h * p with hΔ
  have Δ0 : 0 ≤ Δ := by positivity
  have kp1 : κ' * p ≤ 1 / 100 := by
    calc κ' * p ≤ 1 / 200 * 2 := by gcongr
      _ = _ := by norm_num
  have kp0 : 0 ≤ κ' * p := by positivity
  have Δ1 : Δ ≤ P.ep * P.t := by
    have a1 : Δ ≤ 1 := by
      calc Δ = κ' * p * P.h := by rw [hΔ]; ring
        _ ≤ 1 / 100 * 1 := by gcongr; linarith [sm.h1]
        _ ≤ 1 := by norm_num
    have a2 := F.B.st
    have s1 : P.sg ≤ 1 := (F.B.se.trans F.B.ee).trans (by linarith)
    have a3 : P.sg ^ 3 ≤ P.ep := (pow_le_of_le_one F.B.s0.le s1 (by norm_num)).trans F.B.se
    have : P.sg ^ 3 * P.t ≤ P.ep * P.t := by gcongr
    linarith
  have dD' : DJ P (D + Δ) := ⟨by linarith, by linarith⟩
  have hJ := T D dD
  have hJ' := T _ dD'
  have hs' : P.Win s (D + Δ) := F.dj_win hδ dD' hs.1
  set J := P.J D
  set J' := P.J (D + Δ)
  set μ := κ' * p * (P.h / P.w) with hμ
  have μ0 : 0 ≤ μ := by positivity
  have eΔ : Δ / P.w = μ := by rw [hΔ, hμ]; ring
  have eΔ' : (D + Δ - D) / P.w = μ := by rw [add_sub_cancel_left, eΔ]
  have W1 := F.jw1 hδ dD hJ
  have W1' : P.Win (J - 1) (D + Δ) := F.dj_win hδ dD' W1.1
  have W0 := F.jw0 hδ dD hJ
  have j1 := hJ.j1
  have jw := abs_le.1 hJ.jw
  have J2 : 2 ≤ J := by
    have w6 := sm.w6
    have : (2:ℝ) ≤ J := by
      have := sm.e2
      have : P.et * P.w ≤ 1 / 300 * P.w := by gcongr
      nlinarith [(one_div_le_one_div_of_le (by norm_num) r3 : (1:ℝ) / r ≤ 1 / 3)]
    exact_mod_cast this
  have cJ1 : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub j1]; simp
  have cJ2 : ((J - 2 : ℕ) : ℝ) = J - 2 := by rw [Nat.cast_sub J2]; simp
  have W2 : P.Win (J - 2) D := F.dj_win hδ dD (by rw [cJ2, abs_le]; constructor <;> linarith)
  have W2' : P.Win (J - 2) (D + Δ) := F.dj_win hδ dD' W2.1
  have J'1 : J' ≤ J := by
    have a := F.jw1 hδ dD' hJ'
    have a' : P.Win (J' - 1) D := F.dj_win hδ dD a.1
    have := (F.gD hδ a' a (by linarith)).1
    have := (F.g_iff hδ dD hJ a').1 (by linarith [hJ'.pos])
    have := hJ'.j1; omega
  have J'2 : J ≤ J' + 1 := by
    have a := F.gs hδ W2
    rw [show J - 2 + 1 = J - 1 by omega] at a
    have b := (F.gD hδ W2 W2' (by linarith)).2
    rw [eΔ'] at b
    have c : 2 * r * μ ≤ r * (P.h / P.w) / 16 := by
      calc 2 * r * μ = 2 * (κ' * p) * (r * (P.h / P.w)) := by rw [hμ]; ring
        _ ≤ 2 * (1 / 100) * (r * (P.h / P.w)) := by gcongr
        _ ≤ _ := by linarith
    have := (F.g_iff hδ dD' hJ' W2').1 (by linarith [hJ.pos])
    omega
  have G0 : 0 ≤ P.G s D ∧ (s + 1 ≤ J → P.G s D = 0) := by
    rcases le_or_gt (s + 1) J with h | h
    · have : P.G s D = 0 := by rw [Dat.G, if_pos ((F.g_iff hδ dD hJ hs).2 h)]
      exact ⟨this.ge, fun _ => this⟩
    · obtain ⟨k, rfl⟩ : ∃ k, s = J + k := ⟨s - J, by omega⟩
      exact ⟨(F.G_above hδ dD hJ k hs).1.le, fun h' => by omega⟩
  rcases le_or_gt (s + 1) J with h | h
  · -- below the turn
    have : P.B s (D + Δ) = P.B s D := by
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · rfl
      · obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
        rw [F.B_low' hδ dD' hJ' hs' (by omega), F.B_low' hδ dD hJ hs (by omega)]
    rw [this, sub_self, abs_zero, mul_zero]
    have := G0.1; positivity
  · obtain ⟨k, rfl⟩ : ∃ k, s = J + k := ⟨s - J, by omega⟩
    -- difference of the envelopes
    have base : |P.B J (D + Δ) - P.B J D| ≤ 2 * μ ∧ (P.B J (D + Δ) ≠ P.B J D → r * (P.h / P.w) / 32 ≤ P.G J D) := by
      rw [F.B_J hδ dD hJ]
      rcases Nat.lt_or_ge J' J with hl | hl
      · have ej : J' = J - 1 := by omega
        have e1 := F.B_rec hδ dD' hJ' 0 (F.jw0 hδ dD' hJ')
        have e2 := F.B_J hδ dD' hJ'
        simp only [add_zero] at e1
        rw [e2] at e1
        have e3 : J' + 1 = J := by omega
        rw [e3] at e1
        have g1 := hJ'.neg
        have g2 := hJ.pos
        rw [ej] at g1
        have b := (F.gD hδ W1 W1' (by linarith)).2
        rw [eΔ'] at b
        have e4 : P.B J (D + Δ) - P.x J = -P.g (J - 1) (D + Δ) / r := by
          have : P.x J = P.x (J - 1) + 1 / r := by rw [← x_succ]; congr 1; omega
          rw [e1, this, ej, Dat.g]; field_simp; ring
        constructor
        · rw [e4, abs_of_nonneg (div_nonneg (by linarith) r0.le), div_le_iff₀ r0]; linarith
        · intro _
          have a := (F.gs hδ W1).1
          rw [Nat.sub_add_cancel j1] at a
          rw [(F.G_above hδ dD hJ 0 W0).2.2.2]
          have c : 2 * r * μ ≤ r * (P.h / P.w) / 32 := by
            calc 2 * r * μ = 2 * (κ' * p) * (r * (P.h / P.w)) := by rw [hμ]; ring
              _ ≤ 2 * (1 / 100) * (r * (P.h / P.w)) := by gcongr
              _ ≤ _ := by linarith
          linarith
      · have e : J' = J := le_antisymm J'1 hl
        have := F.B_J hδ dD' hJ'
        rw [e] at this
        rw [this, sub_self, abs_zero]
        exact ⟨by positivity, fun h => absurd rfl h⟩
    have rec_ : ∀ k, P.Win (J + k) D → |P.B (J + k) (D + Δ) - P.B (J + k) D| ≤ 4 * μ * (k + 1) := by
      intro k
      induction k with
      | zero => intro _; have := base.1; simp only [Nat.cast_zero, zero_add, mul_one, add_zero]; linarith
      | succ k ih =>
        intro hk
        have hk0 : P.Win (J + k) D := F.win_mid hδ W0 hk (by omega) (by omega)
        have hk0' : P.Win (J + k) (D + Δ) := F.dj_win hδ dD' hk0.1
        have ih := ih hk0
        obtain ⟨k', hk'⟩ : ∃ k', J + k = J' + k' := ⟨J + k - J', by omega⟩
        have ek : P.Win (J' + k') (D + Δ) := by rw [← hk']; exact hk0'
        have rng : ∀ D₁ J₁ k₁, DJ P D₁ → JF P D₁ J₁ → P.Win (J₁ + k₁) D₁ → |P.B (J₁ + k₁) D₁ - P.x (J₁ + k₁ + 1)| < 5 / 2 * P.et * P.t := fun D₁ J₁ k₁ h1 h2 h3 => by
          have c : k₁ = 0 ∨ P.Win (J₁ + k₁ - 1) D₁ := by
            rcases Nat.eq_zero_or_pos k₁ with h | h
            · exact Or.inl h
            · exact Or.inr (F.win_mid hδ (F.jw0 hδ h1 h2) h3 (by omega) (by omega))
          obtain ⟨y0, y1, y2⟩ := F.env hδ h1 h2 k₁ c
          refine F.rk hδ ?_
          show |_| ≤ _
          rw [abs_of_nonneg y0]
          have : 0 ≤ P.et * P.t := by positivity
          linarith
        have r1 := rng D J k dD hJ hk0
        have r2 := rng _ J' k' dD' hJ' ek
        rw [← hk'] at r2
        have b1 := F.B_rec hδ dD hJ k hk0
        have b2 := F.B_rec hδ dD' hJ' k' ek
        rw [← hk'] at b2
        have L := F.lip (F.win1 hδ hk0') r2 r1
        have R := F.rais (F.win1 hδ hk0) (F.win1 hδ hk0') Δ0 r1.le
        have R2 := R.2.2
        rw [eΔ] at R2
        have kw : ((k:ℝ) + 1) ≤ 4 * (P.et * P.w) := by
          have a := abs_le.1 hk0.1
          push_cast at a; linarith
        have t1 : 2 / P.w * |P.B (J + k) (D + Δ) - P.B (J + k) D| ≤ 2 * μ := by
          calc _ ≤ 2 / P.w * (4 * μ * (k + 1)) := by gcongr
            _ ≤ 2 / P.w * (4 * μ * (4 * (P.et * P.w))) := by gcongr
            _ = 2 * μ * (16 * P.et) := by field_simp; ring
            _ ≤ 2 * μ * 1 := by gcongr; linarith
            _ = _ := mul_one _
        rw [← add_assoc, b1, b2]
        have e : P.B (J + k) (D + Δ) + P.H (J + k) (D + Δ) (P.B (J + k) (D + Δ)) - (P.B (J + k) D + P.H (J + k) D (P.B (J + k) D))
            = (P.B (J + k) (D + Δ) - P.B (J + k) D) + (P.H (J + k) (D + Δ) (P.B (J + k) (D + Δ)) - P.H (J + k) (D + Δ) (P.B (J + k) D))
              + (P.H (J + k) (D + Δ) (P.B (J + k) D) - P.H (J + k) D (P.B (J + k) D)) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_of_nonneg R.1]
        push_cast; linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [add_zero]
      by_cases hd : P.B J (D + Δ) = P.B J D
      · rw [hd, sub_self, abs_zero, mul_zero]
        have := G0.1; simp only [add_zero] at this; positivity
      · have g := base.2 hd
        calc r * |P.B J (D + Δ) - P.B J D| ≤ r * (2 * μ) := by gcongr; exact base.1
          _ = 64 * (κ' * p) * (r * (P.h / P.w) / 32) := by rw [hμ]; ring
          _ ≤ 256 * (κ' * p) * P.G J D := by gcongr; norm_num
          _ = _ := by ring
    · have g := (F.G_above hδ dD hJ k hs).2.2.1 hk
      calc r * |P.B (J + k) (D + Δ) - P.B (J + k) D| ≤ r * (4 * μ * (k + 1)) := by gcongr; exact rec_ k hs
        _ = 256 * (κ' * p) * (r * (P.h / P.w) * (k + 1) / 64) := by rw [hμ]; ring
        _ ≤ 256 * (κ' * p) * P.G (J + k) D := by gcongr
        _ = _ := by ring
end Corner
