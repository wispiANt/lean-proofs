module

public import FixedProof.Step.MoveB
public import FixedProof.Step.MoveC

@[expose] public section

/-! **Proposition 36**: moving the cut. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

theorem StepAt.mono {r n m d K : ℕ} {h : ℝ} {F : Finset (Finset (Fin n))} {δ₀ ε ε' : ℝ} {D D' : ℕ} (H : StepAt r n m d K h F δ₀ ε D)
    (h1 : ε ≤ ε') (h2 : D' ≤ D) : StepAt r n m d K h F δ₀ ε' D' := by
  obtain ⟨L, a, b, x1, x2, x3, x4, x5⟩ := H
  exact ⟨L, a, b, (Nat.mul_le_mul_right _ h2).trans x1, x2, x3, x4, x5.trans (by gcongr)⟩

/-- if a slab count is close to an integer in mean square, then its mean `(a - b) / r` is an integer -/
theorem int_mean {n m a b r : ℕ} (hr : 0 < r) (ha : a ≤ m) (T : Equiv.Perm (Fin n) → ℤ) (X : Equiv.Perm (Fin n) → Finset (Fin n)) {e : ℝ}
    (h : avg n m (fun σ => ((T σ : ℝ) - (lin (slab m a b) (X σ) - ((a : ℝ) - b) / r)) ^ 2) ≤ e) (he : e * (r : ℝ) ^ 2 < 1) :
    ∃ ν : ℤ, (a : ℤ) - b = r * ν := by
  by_contra hno
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have : 1 / (r : ℝ) ^ 2 ≤ avg n m (fun σ => ((T σ : ℝ) - (lin (slab m a b) (X σ) - ((a : ℝ) - b) / r)) ^ 2) := by
    rw [← avg_const (n := n) (m := m) (1 / (r : ℝ) ^ 2)]
    refine avg_mono fun σ _ => ?_
    obtain ⟨z, hz⟩ : ∃ z : ℤ, lin (slab m a b) (X σ) = z := ⟨((X σ ∩ seg n (m - a) m).card : ℤ) - (X σ ∩ seg n m (m + b)).card, by rw [lin_slab ha]; push_cast; rfl⟩
    have h1 : (r * (T σ - z) + (a - b) : ℤ) ≠ 0 := fun h0 => hno ⟨z - T σ, by linear_combination h0⟩
    have h2 : (1 : ℝ) ≤ ((r * (T σ - z) + (a - b) : ℤ) : ℝ) ^ 2 := by
      have := Int.one_le_abs h1
      have : (1 : ℤ) ≤ (r * (T σ - z) + (a - b) : ℤ) ^ 2 := by rw [← sq_abs]; nlinarith
      exact_mod_cast this
    rw [hz, div_le_iff₀ (by positivity)]
    refine h2.trans_eq ?_
    push_cast; field_simp; ring
  rw [div_le_iff₀ (by positivity)] at this
  have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (r : ℝ) ^ 2)
  linarith

/-- the statement of `Cut.bad_step` for fixed `δ₀` and `C₁` -/
def BadStep (r : ℕ) (δ₀ C₁ : ℝ) : Prop := ∀ (A : ℕ) (ε' : ℝ), 1 ≤ A → 0 < ε' →
    ∃ (ε : ℝ) (D : ℕ) (η₀ : ℝ), 0 < ε ∧ 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ → StepAt r n m d K h F δ₀ ε D →
      ∃ a b : ℕ, a ≤ m ∧ m + b ≤ n ∧ (a : ℝ) + b ≤ C₁ * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
        (∃ T : Equiv.Perm (Fin n) → ℤ, avg n m (fun σ => ((T σ : ℝ) - (lin (slab m a b) (chain m d σ K) - ((a : ℝ) - b) / r)) ^ 2) ≤
          ε' * (transition r m d K F δ₀ : ℝ) ^ 2) ∧
        ∀ j : ℤ, |j| ≤ (A * transition r m d K F δ₀ : ℕ) → ∀ θ : ℝ, 0 < θ →
          pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ Bad r m K a b F θ X) ≤ weight n d m K * (ε' * (transition r m d K F δ₀ : ℝ) ^ 2 / θ ^ 2)

/-- `S H` is small, and all widths within `C₁ S²` are again cuts -/
theorem near_widths {r : ℕ} (hr : 3 ≤ r) {δ₀ C₁ ηb Q : ℝ} (δ0 : 0 < δ₀) (C1 : 1 ≤ C₁) (hb : 0 < ηb) (Q1 : 1 ≤ Q) : ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → ∀ S : ℕ, S = transition r m d K F δ₀ →
      1000000 * r * η ≤ 1 ∧ 1 ≤ S ∧ (S : ℝ) * HH h m * Q ≤ 1 ∧ 16 * (C₁ * (S : ℝ) ^ 2) ≤ m ∧
      ∀ m' K' : ℕ, m' = t + r * K' → |(m' : ℝ) - m| ≤ C₁ * (S : ℝ) ^ 2 → ∃ η', η' ≤ ηb ∧ Cut r n t u d m' K' h η' F ∧ 1000000 * r * η' ≤ 1 ∧
        weight n d m K ≤ 48 * Real.exp (2000 * r ^ 2) * weight n d m' K' ∧ HH h m' ≤ 2 * HH h m := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨ηc, hηc⟩ : ∃ ηc, ηc = min ηb (1 / (1000000 * (r : ℝ))) := ⟨_, rfl⟩
  have c0 : 0 < ηc := by rw [hηc]; positivity
  have c1 : 1000000 * (r : ℝ) * ηc ≤ 1 := by
    have : ηc ≤ 1 / (1000000 * (r : ℝ)) := hηc ▸ min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have c2 : ηc ≤ ηb := hηc ▸ min_le_left _ _
  obtain ⟨κw, kw0, kw1, HW⟩ := Cut.move_width hr c0 c1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Q + 16 * C₁ + C₁ / κw := ⟨_, rfl⟩
  have z4 : 0 < C₁ / κw := by positivity
  have P1 : 1 ≤ P := by rw [hP]; linarith
  have P0 : 0 < P := by linarith
  obtain ⟨ηs, hs0, HS⟩ := Cut.trans_spec hr (κ := 1 / P) δ0 (by positivity) (by rw [div_le_one P0]; exact P1)
  refine ⟨min ηs κw, by positivity, fun {n t u d m K h η F} c hη S hS => ?_⟩
  have w3 := hη.trans (min_le_left _ _)
  have w4 := hη.trans (min_le_right _ _)
  obtain ⟨t1, _, t3, _⟩ := HS c w3
  rw [← hS] at t1 t3
  have H0 := c.HH0; have m0 := c.m0'
  have S1 : (1 : ℝ) ≤ S := by exact_mod_cast t1
  obtain ⟨x, hx⟩ : ∃ x, x = (S : ℝ) * HH h m := ⟨_, rfl⟩
  have xp : 0 < x := by rw [hx]; positivity
  rw [← hx] at t3 ⊢
  rw [le_div_iff₀ P0] at t3
  have xq : ∀ {y : ℝ}, y ≤ P → x * y ≤ 1 := fun {y} hy => (mul_le_mul_of_nonneg_left hy xp.le).trans t3
  have x_1 : x ≤ 1 := by have := xq P1; linarith
  have Cx : C₁ * (S : ℝ) ^ 2 * HH h m ^ 2 = x * C₁ * x := by rw [hx]; ring
  have xw : C₁ * (S : ℝ) ^ 2 * HH h m ^ 2 ≤ κw := by
    have h1 := xq (y := C₁ / κw) (by rw [hP]; linarith)
    rw [← mul_div_assoc, div_le_one kw0] at h1
    have : 0 < x * C₁ := by positivity
    rw [Cx]; nlinarith
  refine ⟨le_trans (by gcongr; exact w4.trans kw1) c1, t1, xq (by rw [hP]; linarith), ?_, fun m' K' h1 h2 => ?_⟩
  · have h1 : C₁ * (S : ℝ) ^ 2 * (1 / m) ≤ C₁ * (S : ℝ) ^ 2 * HH h m ^ 2 := by gcongr; exact c.inv_m_le
    have h2 := xq (y := 16 * C₁) (by rw [hP]; linarith)
    rw [Cx, mul_one_div, div_le_iff₀ m0] at h1
    have h4 : x * C₁ * x ≤ 1 / 16 := by nlinarith [mul_pos xp (by linarith : 0 < C₁)]
    nlinarith
  · obtain ⟨g1, g2, g3, _⟩ := HW c w4 h1 ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans xw)
    exact ⟨ηc, c2, g1, c1, g2, g3⟩

set_option maxHeartbeats 1000000 in
/-- Proposition 36 for large `S` -/
theorem move_cut_large {r : ℕ} (hr : 3 ≤ r) {δ₀ C₁ : ℝ} (δ0 : 0 < δ₀) (C1 : 1 ≤ C₁) (HB : BadStep r δ₀ C₁) : ∃ (S₀ : ℕ) (ε : ℝ) (D : ℕ) (η₀ : ℝ), 0 < ε ∧ 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → StepAt r n m d K h F δ₀ ε D →
      S₀ ≤ transition r m d K F δ₀ →
      ∃ m' K' : ℕ, m' = t + r * K' ∧ |(m' : ℝ) - m| ≤ C₁ * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
        2 * transition r m' d K' F δ₀ ≤ transition r m d K F δ₀ := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have C0 : 0 < C₁ := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have E0 : 0 < E := by linarith
  -- constants for large `S`
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = ⌈1024 * C₁⌉₊ := ⟨_, rfl⟩
  have M1 : 1024 * C₁ ≤ M₂ := hM₂ ▸ Nat.le_ceil _
  have M2 : 1 ≤ M₂ := by have : (1 : ℝ) ≤ M₂ := by linarith
                         exact_mod_cast this
  have M2' : (1 : ℝ) ≤ M₂ := by exact_mod_cast M2
  obtain ⟨A, hA⟩ : ∃ A, A = max (12 * M₂) ⌈64 * C₁ / δ₀⌉₊ := ⟨_, rfl⟩
  have A1 : 12 * M₂ ≤ A := hA ▸ le_max_left _ _
  have A2 : 64 * C₁ / δ₀ ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast hA ▸ le_max_right _ _)
  have A4 : 1 ≤ A := by omega
  have A5 : (1 : ℝ) ≤ A := by exact_mod_cast A4
  have A6 : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ δ0] at A2
  have A2' : 64 * C₁ ≤ δ₀ * (A : ℝ) ^ 2 := by nlinarith
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ, Dn = 3 * A * (768 * E ^ 2) := ⟨_, rfl⟩
  have Dn0 : 0 < Dn := by rw [hDn]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = δ₀ / (4 * 32768 * E * Dn) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(2000 * (r : ℝ) ^ 2)) * Real.exp (-(1000 * r * (M₂ : ℝ) ^ 2 / κ)) / 16 := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = min (δ₀ / (4 * 1024 * Dn)) (X / 2) := ⟨_, rfl⟩
  have e10 : 0 < e₁ := by rw [he₁]; positivity
  have e11 : e₁ < X := by have : e₁ ≤ X / 2 := he₁ ▸ min_le_right _ _
                          linarith
  have e12 : 3 * A * (1024 * e₁ + 32768 * E * κ) * (768 * E ^ 2) < δ₀ := by
    have h1 : 1024 * e₁ ≤ δ₀ / (4 * Dn) := by
      calc _ ≤ 1024 * (δ₀ / (4 * 1024 * Dn)) := by gcongr; exact he₁ ▸ min_le_left _ _
        _ = _ := by field_simp
    have h2 : 32768 * E * κ = δ₀ / (4 * Dn) := by rw [hκ]; field_simp
    calc _ = Dn * (1024 * e₁ + 32768 * E * κ) := by rw [hDn]; ring
      _ ≤ Dn * (δ₀ / (4 * Dn) + δ₀ / (4 * Dn)) := by rw [h2]; gcongr
      _ = δ₀ / 2 := by field_simp; norm_num
      _ < _ := by linarith
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = max 16 ⌈96 * r * M₂ / κ⌉₊ := ⟨_, rfl⟩
  have s1 : 16 ≤ S₀ := hS₀ ▸ le_max_left _ _
  have s2 : 96 * r * (M₂ : ℝ) ≤ κ * S₀ := by
    have : 96 * r * M₂ / κ ≤ S₀ := (Nat.le_ceil _).trans (by exact_mod_cast hS₀ ▸ le_max_right _ _)
    rw [div_le_iff₀ κ0] at this; linarith
  have s3 : (16 : ℝ) ≤ S₀ := by exact_mod_cast s1
  obtain ⟨ε₁, D₁, η₁, x1, x2, H₁⟩ := HB A e₁ A4 e10
  obtain ⟨ηt, ht0, HT⟩ := Cut.trans_spec hr δ0 one_pos le_rfl
  have z1 : 0 < 64 * C₁ * (M₂ : ℝ) := by positivity
  have z2 : 0 < 1000 * C₁ * (A : ℝ) := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 64 * C₁ * M₂ + 12 * M₂ + 1000 * C₁ * A + 1 := ⟨_, rfl⟩
  obtain ⟨ηn, hn0, HN⟩ := near_widths hr (Q := Q) δ0 C1 ht0 (by rw [hQ]; linarith)
  refine ⟨S₀, ε₁, D₁, min η₁ ηn, x1, by positivity, fun {n t u d m K h η F} c hη hst hSS => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = transition r m d K F δ₀ := ⟨_, rfl⟩
  obtain ⟨hs, t1, SQ, _, move⟩ := HN c (hη.trans (min_le_right _ _)) S hS
  have xq : ∀ {y : ℝ}, y ≤ Q → (S : ℝ) * HH h m * y ≤ 1 := fun {y} hy => (mul_le_mul_of_nonneg_left hy (by have := c.HH0; positivity)).trans SQ
  have S1 : (1 : ℝ) ≤ S := by exact_mod_cast t1
  obtain ⟨a, b, ha, hb, hab, _, bad⟩ := H₁ c (hη.trans (min_le_left _ _)) hst
  rw [← hS] at hSS hab bad ⊢
  have S2 : (S₀ : ℝ) ≤ S := by exact_mod_cast hSS
  have k1 : 96 * r * (M₂ : ℝ) ≤ κ * S := s2.trans (by gcongr)
  by_cases hmin : (a : ℝ) ≤ κ * (S : ℝ) ^ 2 ∨ (b : ℝ) ≤ κ * (S : ℝ) ^ 2
  · have hrS : (r : ℝ) ≤ κ * (S : ℝ) ^ 2 := by
      have : (r : ℝ) ≤ 96 * r * M₂ := by nlinarith
      have : κ * S ≤ κ * (S : ℝ) ^ 2 := by gcongr; nlinarith
      linarith
    obtain ⟨m', K', y, h1, h2, h3, h4⟩ := c.big_case hs (s1.trans hSS) A4 C1 δ0 ha hb hab hmin hrS (xq (by rw [hQ]; linarith)) A2' bad
      (fun m' K' h1 h2 => (move m' K' h1 h2).imp fun _ h => h.2) (by rw [← hE]; exact e12)
    refine ⟨m', K', h1, h2, ?_⟩
    by_contra hcon; push Not at hcon
    obtain ⟨η', c3, c', _⟩ := move m' K' h1 h2
    obtain ⟨_, _, _, t4⟩ := HT c' c3
    have h5 := t4 (transition r m' d K' F δ₀ - 1) (by omega) (by omega)
    have h6 : 2 * (transition r m' d K' F δ₀ - 1) ≤ (r - 1) * (transition r m' d K' F δ₀ - 1) := Nat.mul_le_mul_right _ (by omega)
    have h7 := c'.acc_anti (show K' + y ≤ K' + ((r - 1) * (transition r m' d K' F δ₀ - 1) + 1) by omega)
    linarith
  · push Not at hmin
    exact (c.two_slabs hs t1 M2 κ0 ha hb hab hmin.1.le hmin.2.le k1 (by nlinarith) (xq (by rw [hQ]; linarith))
      (fun j hj θ hθ => bad j (hj.trans (by exact_mod_cast Nat.mul_le_mul_right _ A1)) θ hθ) (hX ▸ e11)).elim

set_option maxHeartbeats 1000000 in
/-- Proposition 36 for bounded `S` -/
theorem move_cut_small {r : ℕ} (hr : 3 ≤ r) {δ₀ C₁ : ℝ} (δ0 : 0 < δ₀) (C1 : 1 ≤ C₁) (HB : BadStep r δ₀ C₁) (S₀ : ℕ) (s1 : 1 ≤ S₀) : ∃ (ε : ℝ) (D : ℕ) (η₀ : ℝ), 0 < ε ∧ 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → StepAt r n m d K h F δ₀ ε D →
      transition r m d K F δ₀ < S₀ → ∃ m' K' : ℕ, m' = t + r * K' ∧ m' ≤ n ∧ F = block n d m' K' := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have C0 : 0 < C₁ := by linarith
  obtain ⟨δd, ηd, dd0, hd0, HD⟩ := Cut.charge_d hr
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have E0 : 0 < E := by linarith
  have s3 : (1 : ℝ) ≤ S₀ := by exact_mod_cast s1
  obtain ⟨A, hA⟩ : ∃ A, A = max 1 ⌈64 * C₁ / δd⌉₊ := ⟨_, rfl⟩
  have A3 : 64 * C₁ / δd ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast hA ▸ le_max_right _ _)
  have A4 : 1 ≤ A := hA ▸ le_max_left _ _
  rw [div_le_iff₀ dd0] at A3
  obtain ⟨R, hR⟩ : ∃ R, R = ⌈C₁ * (S₀ : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have R1 : C₁ * (S₀ : ℝ) ^ 2 ≤ R := hR ▸ Nat.le_ceil _
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = max R A := ⟨_, rfl⟩
  have B1 : R ≤ A₂ := hA₂ ▸ le_max_left _ _
  have B2 : A ≤ A₂ := hA₂ ▸ le_max_right _ _
  have B3 : (1 : ℝ) ≤ A₂ := by exact_mod_cast A4.trans B2
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = 4 * r * 4 ^ R * E + 3 * A₂ * S₀ * (96 * E) / δd + (r : ℝ) ^ 2 := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = 1 / (2 * V * (S₀ : ℝ) ^ 2) := ⟨_, rfl⟩
  have e20 : 0 < e₂ := by rw [he₂]; positivity
  have e21 : e₂ * (S₀ : ℝ) ^ 2 * V < 1 := by
    have : e₂ * (S₀ : ℝ) ^ 2 * V = 1 / 2 := by rw [he₂]; field_simp
    linarith
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = e₂ * (S₀ : ℝ) ^ 2 := ⟨_, rfl⟩
  have y00 : 0 < y0 := by rw [hy0]; positivity
  rw [← hy0] at e21
  have q1 : 0 < 4 * r * 4 ^ R * E := by positivity
  have q2 : 0 < 3 * A₂ * S₀ * (96 * E) / δd := by positivity
  have q3 : 0 < (r : ℝ) ^ 2 := by positivity
  have e22 : 4 * r * 4 ^ R * y0 < Real.exp (-(2000 * r ^ 2)) := by
    rw [Real.exp_neg, ← hE, lt_inv_comm₀ (by positivity) E0, ← one_div, lt_div_iff₀ (by positivity)]
    calc _ = y0 * (4 * r * 4 ^ R * E) := by ring
      _ ≤ y0 * V := by gcongr; rw [hV]; linarith
      _ < 1 := e21
  have e23 : 3 * (A₂ * S₀) * y0 * (96 * E) < δd := by
    have : y0 * (3 * A₂ * S₀ * (96 * E) / δd) < 1 := lt_of_le_of_lt (by gcongr; rw [hV]; linarith) e21
    rw [← mul_div_assoc, div_lt_one dd0] at this; linarith
  have e24 : y0 * (r : ℝ) ^ 2 < 1 := lt_of_le_of_lt (by gcongr; rw [hV]; linarith) e21
  obtain ⟨ε₂, D₂, η₂, x3, x4, H₂⟩ := HB A₂ e₂ (A4.trans B2) e20
  have z3 : 0 < 16 * C₁ * (S₀ : ℝ) := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = A₂ + 16 * C₁ * S₀ + 1 := ⟨_, rfl⟩
  obtain ⟨ηn, hn0, HN⟩ := near_widths hr (Q := Q) δ0 C1 hd0 (by rw [hQ]; linarith)
  refine ⟨ε₂, D₂, min η₂ ηn, x3, by positivity, fun {n t u d m K h η F} c hη hst hSS => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = transition r m d K F δ₀ := ⟨_, rfl⟩
  obtain ⟨hs, t1, SQ, mm, move⟩ := HN c (hη.trans (min_le_right _ _)) S hS
  have xq : ∀ {y : ℝ}, y ≤ Q → (S : ℝ) * HH h m * y ≤ 1 := fun {y} hy => (mul_le_mul_of_nonneg_left hy (by have := c.HH0; positivity)).trans SQ
  obtain ⟨a, b, ha, hb, hab, ⟨T, hT⟩, bad⟩ := H₂ c (hη.trans (min_le_left _ _)) hst
  rw [← hS] at hSS hab bad hT
  have H0 := c.HH0
  by_contra hne
  push Not at hne
  have S2 : (S : ℝ) ≤ S₀ := by exact_mod_cast hSS.le
  have ey : e₂ * (S : ℝ) ^ 2 ≤ y0 := by rw [hy0]; gcongr
  obtain ⟨ν, hν⟩ := int_mean (by omega) ha T _ (hT.trans ey) e24
  have hν' : ((a : ℝ) - b) / r = ν := by
    have : (a : ℝ) - b = r * ν := by exact_mod_cast hν
    rw [this]; field_simp
  have abR : a + b ≤ R := by
    have : (a : ℝ) + b ≤ R := hab.trans (le_trans (by gcongr) R1)
    exact_mod_cast this
  have AH : ((A₂ * S : ℕ) : ℝ) * HH h m ≤ 1 := by
    have := xq (y := A₂) (by rw [hQ]; linarith)
    push_cast; linarith
  have RAS : R ≤ A₂ * S := B1.trans (Nat.le_mul_of_pos_right _ t1)
  have W0 := c.W0
  have bad1 : ∀ j : ℤ, |j| ≤ (A₂ * S : ℕ) → pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ Bad r m K a b F 1 X) ≤ weight n d m K * y0 :=
    fun j hj => (bad j hj 1 one_pos).trans (by rw [one_pow, div_one]; gcongr)
  by_cases hz : a = 0 ∨ b = 0
  · obtain ⟨i, l, hi, hl⟩ : ∃ i l : ℕ, a = r * i ∧ b = r * l := by
      rcases hz with rfl | rfl
      · refine ⟨0, (-ν).toNat, by simp, ?_⟩
        have h1 : ν ≤ 0 := by
          by_contra h; push Not at h
          have : 0 < (r : ℤ) * ν := by positivity
          push_cast at hν; omega
        zify; rw [Int.toNat_of_nonneg (by omega)]; push_cast at hν; linarith
      · refine ⟨ν.toNat, 0, ?_, by simp⟩
        have h1 : 0 ≤ ν := by
          by_contra h; push Not at h
          have : (r : ℤ) * ν < 0 := mul_neg_of_pos_of_neg (by omega) h
          push_cast at hν; omega
        zify; rw [Int.toNat_of_nonneg h1]; push_cast at hν; linarith
    have a0 : (0 : ℝ) ≤ a := by positivity
    have b0 : (0 : ℝ) ≤ b := by positivity
    have ps := c.pure_shift (i := i) (l := l) (by rw [← hi]; nlinarith)
    rw [← hi, ← hl] at ps
    obtain ⟨m', K', h1, h2, h3⟩ := c.small_case hs (M := A₂ * S) (δ := δd) (Nat.mul_pos (by omega) t1) dd0 hz hi hl ps hb hab AH
      (by
        have h2 := xq (y := 16 * C₁ * S₀) (by rw [hQ]; linarith)
        refine le_trans ?_ h2
        calc _ = S * HH h m * (16 * C₁ * S) := by ring
          _ ≤ _ := by gcongr)
      (by
        push_cast
        have h1 : 8 * C₁ ≤ δd * (A₂ : ℝ) ^ 2 := by
          have : (A : ℝ) ≤ A₂ := by exact_mod_cast B2
          have : (A₂ : ℝ) ≤ (A₂ : ℝ) ^ 2 := by nlinarith
          nlinarith
        calc _ = 8 * C₁ * (S : ℝ) ^ 2 := by ring
          _ ≤ δd * (A₂ : ℝ) ^ 2 * (S : ℝ) ^ 2 := by gcongr
          _ = _ := by ring) bad1
      (fun m' K' h1 h2 => (move m' K' h1 h2).imp fun _ h => h.2)
      (by
        rw [← hE]; refine lt_of_le_of_lt ?_ e23
        push_cast; gcongr)
    obtain ⟨η', c2, c', _⟩ := move m' K' h1 h2
    have := HD c' c2 (hne m' K' h1 c'.mn)
    linarith
  · push Not at hz
    exact c.two_labels hs ha hb (Nat.one_le_iff_ne_zero.mpr hz.1) (Nat.one_le_iff_ne_zero.mpr hz.2) abR hν' (le_trans (by gcongr) AH)
      (fun j hj => bad1 j (hj.trans (by exact_mod_cast RAS))) e22


/-- **Proposition 36.** At a cut `m` with (S) and (Step) the family is a block at some pure width, or there is a pure width `m'` with
`|m' - m| ≤ C S²` and `S(m') ≤ S(m) / 2`. -/
theorem move_cut {r : ℕ} (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∃ C : ℝ, 1 ≤ C ∧ ∃ (ε : ℝ) (D : ℕ) (η₀ : ℝ), 0 < ε ∧ 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → StepAt r n m d K h F δ₀ ε D →
      (∀ m' K' : ℕ, m' = t + r * K' → m' ≤ n → F ≠ block n d m' K') →
      ∃ m' K' : ℕ, m' = t + r * K' ∧ |(m' : ℝ) - m| ≤ C * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
        2 * transition r m' d K' F δ₀ ≤ transition r m d K F δ₀ := by
  obtain ⟨δ₁, d1, HB⟩ := Cut.bad_step hr
  refine ⟨δ₁, d1, fun δ₀ δ0 hδ => ?_⟩
  obtain ⟨C₁, C1, HB⟩ := HB δ₀ δ0 hδ
  have HB : BadStep r δ₀ C₁ := HB
  obtain ⟨S₀, ε₁, D₁, η₁, x1, x2, H₁⟩ := move_cut_large hr δ0 C1 HB
  obtain ⟨ε₂, D₂, η₂, x3, x4, H₂⟩ := move_cut_small hr δ0 C1 HB (max S₀ 1) (le_max_right _ _)
  refine ⟨C₁, C1, min ε₁ ε₂, max D₁ D₂, min η₁ η₂, by positivity, by positivity, fun {n t u d m K h η F} c hη hst hne => ?_⟩
  rcases le_or_gt S₀ (transition r m d K F δ₀) with h | h
  · exact H₁ c (hη.trans (min_le_left _ _)) (hst.mono (min_le_left _ _) (le_max_left _ _)) h
  · obtain ⟨m', K', h1, h2, h3⟩ := H₂ c (hη.trans (min_le_right _ _)) (hst.mono (min_le_right _ _) (le_max_right _ _)) (h.trans_le (le_max_left _ _))
    exact absurd h3 (hne m' K' h1 h2)

end Last
