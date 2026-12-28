module

public import FixedProof.Step.Light

@[expose] public section

/-! Proposition 38, the estimate: (10.1), (12.1) and Lemma 32 give (Step), if the clip is suitable. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

/-- `e` is positive, `A x ≤ e / 2` for small `x` -/
theorem small_of {A e : ℝ} (hA : 0 ≤ A) (he : 0 < e) : 0 < e / (2 * (A + 1)) ∧ ∀ x ≤ e / (2 * (A + 1)), A * x ≤ e / 2 := by
  refine ⟨by positivity, fun x hx => ?_⟩
  calc A * x ≤ A * (e / (2 * (A + 1))) := by gcongr
    _ = e / 2 * (A / (A + 1)) := by field_simp
    _ ≤ e / 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = _ := mul_one _

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

namespace Cut

/-- the densities of the designations are near `r h` -/
theorem design_near (c : Cut r n t u d m K h η F) :
    |((t - 1 : ℕ) : ℝ) / m - r * h| ≤ 2 * r * η * h ∧ |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - r * h| ≤ 2 * r * η * h ∧
      1 / (m : ℝ) ≤ η * h ∧ 1 / (m : ℝ) ≤ η ∧ 1 / ((n - m : ℕ) : ℝ) ≤ 2 * (1 / m) := by
  have r3 := c.r3; have m0 := c.m0'; have hh := c.hh; have η1 := c.η1; have N0 := c.N0'; have η0 := c.η0; have mn := c.hN
  have a1 : 1 / (m : ℝ) ≤ η * h := by rw [div_le_iff₀ m0]; have := c.large; linarith
  have a2 : 1 / (m : ℝ) ≤ η := by rw [div_le_iff₀ m0]; have := c.m_sq; nlinarith
  have a3 : 1 / ((n - m : ℕ) : ℝ) ≤ 2 * (1 / m) := by
    rw [c.N_cast, mul_one_div, div_le_div_iff₀ N0 m0]; nlinarith
  have ht : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub c.ht]; simp
  have hut : ((u + t - 1 : ℕ) : ℝ) = t + u - 1 := by rw [Nat.cast_sub (by have := c.ht; omega)]; push_cast; ring
  have g : 2 * (η * h) ≤ r * η * h := by
    have : 0 ≤ η * h := by positivity
    nlinarith
  refine ⟨?_, ?_, a1, a2, a3⟩
  · have := abs_le.mp c.tm
    rw [ht, sub_div, abs_le]; have : 0 < 1 / (m : ℝ) := by positivity
    constructor <;> linarith [this, (abs_le.mp c.tm).1, (abs_le.mp c.tm).2]
  · rw [c.N_cast] at a3 ⊢
    rw [hut, sub_div, abs_le]; have : 0 < 1 / ((n : ℝ) - m) := by positivity
    constructor <;> linarith [this, (abs_le.mp c.tN).1, (abs_le.mp c.tN).2]

end Cut

/-- the constants of the proof -/
theorem constants (r : ℕ) (hr : 3 ≤ r) {C G C' e : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hC' : 0 ≤ C') (e0 : 0 < e) : ∃ τ ε₂ κ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < ε₂ ∧ ε₂ ≤ 1 ∧ 0 < κ ∧ κ ≤ 1 ∧
    r * (C + 1) * τ ≤ e / 2 ∧ (r * (4 * r + 2) + 120 * r ^ 3 * G / e) * ε₂ ≤ e / 2 ∧ 10000 * r ^ 2 * κ ≤ τ ∧
    (C' + 200 * r ^ 3 + 64 * r ^ 2 * (1 + G) * G ^ 2 + 30 * r * G ^ 2 + 40 * r ^ 2 * (1 + G) + 25 * r ^ 2 * (C + 1)) * κ ≤ e / 2 := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨a1, a2⟩ := small_of (A := r * (C + 1)) (by positivity) e0
  obtain ⟨b1, b2⟩ := small_of (A := r * (4 * r + 2) + 120 * r ^ 3 * G / e) (by positivity) e0
  obtain ⟨c1, c2⟩ := small_of (A := C' + 200 * r ^ 3 + 64 * r ^ 2 * (1 + G) * G ^ 2 + 30 * r * G ^ 2 + 40 * r ^ 2 * (1 + G) + 25 * r ^ 2 * (C + 1)) (by positivity) e0
  refine ⟨min 1 _, min 1 _, min 1 (min (min 1 (e / (2 * (r * (C + 1) + 1))) / (10000 * r ^ 2)) _), lt_min one_pos a1, min_le_left _ _, lt_min one_pos b1, min_le_left _ _,
    lt_min one_pos (lt_min (div_pos (lt_min one_pos a1) (by positivity)) c1), min_le_left _ _, a2 _ (min_le_right _ _), b2 _ (min_le_right _ _), ?_,
    c2 _ ((min_le_right _ _).trans (min_le_right _ _))⟩
  calc _ ≤ 10000 * (r : ℝ) ^ 2 * (min 1 (e / (2 * (r * (C + 1) + 1))) / (10000 * r ^ 2)) := by
        gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
    _ = _ := by field_simp

/-- the sum of the errors, `W = h S²` -/
theorem core_sum {r C G C' e τ ε₂ κ h s M x U m₁ m₂ ET ET2 V E v' β δ X : ℝ} (r3 : 3 ≤ r) (hG : 0 ≤ G) (hC' : 0 ≤ C') (e0 : 0 < e) (τ0 : 0 < τ) (τ1 : τ ≤ 1)
    (ε20 : 0 < ε₂) (ε21 : ε₂ ≤ 1) (κ0 : 0 < κ) (hκτ : κ ≤ τ) (hh : 0 < h) (hs : 1 ≤ s)
    (k1 : r * (C + 1) * τ ≤ e / 2) (k2 : (r * (4 * r + 2) + 120 * r ^ 3 * G / e) * ε₂ ≤ e / 2)
    (k4 : (C' + 64 * r ^ 2 * (1 + G) * G ^ 2 + 30 * r * G ^ 2) * κ ≤ e / 2)
    (M0 : 0 ≤ M) (hM : M ≤ C * s ^ 2) (v0 : 0 < v') (v1 : v' ≤ 1) (v2 : 1 / v' ≤ 2 * r)
    (hx : x ≤ G * s) (x0 : 0 ≤ x) (hM' : √M ≤ G * s) (hU : U ≤ κ * h * s ^ 2)
    (hET : |ET| ≤ ε₂ * s) (hET2 : ET2 ≤ v' * M + ε₂ * s ^ 2) (hd : -ET ≤ (1 / v' + τ) * h * (ET2 + ET) + U)
    (h1 : m₁ ≤ κ * h) (hm1 : m₁ ≤ κ) (m10 : 0 ≤ m₁) (hm2 : m₂ ≤ 2 * m₁) (hV : V ≤ 3 * (10 * r * (2 * r * h) / e) * x) (V0 : 0 ≤ V)
    (hE : E ≤ 2 * ε₂ * s) (E0 : 0 ≤ E) (hβ : β ≤ 2 * r * (1 + G) * κ) (hδ : δ ≤ 2 * r * κ * h)
    (hX : r * h * X ≤ -(r * ET) + C' * s ^ 2 * m₁ + r * (V * E) + (16 * β * (2 * r * h) + 4 * (2 * r * h) * m₁ + 4 * (2 * r * h) * m₂ + 2 * δ) * (√M * x)) :
    X ≤ M + e * s ^ 2 := by
  have r0 : 0 < r := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = h * s ^ 2 := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  have vv : 1 / v' * v' = 1 := by field_simp
  have iv : 0 < 1 / v' := by positivity
  have t1 : -(r * ET) ≤ r * h * M + r * (C + 1) * τ * W + r * (4 * r + 2) * ε₂ * W := by
    have a1 : ET2 + ET ≤ v' * M + 2 * ε₂ * s ^ 2 := by
      have : ET ≤ ε₂ * s := (le_abs_self _).trans hET
      have : ε₂ * s ≤ ε₂ * s ^ 2 := by gcongr; nlinarith
      linarith
    have a2 : -ET ≤ (1 / v' + τ) * h * (v' * M + 2 * ε₂ * s ^ 2) + κ * h * s ^ 2 := by
      refine hd.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) hU)
    have a3 : (1 / v' + τ) * h * (v' * M + 2 * ε₂ * s ^ 2) = h * M + τ * h * (v' * M) + (1 / v' + τ) * (2 * ε₂) * W := by
      rw [hW]; linear_combination (h * M) * vv
    have a4 : τ * h * (v' * M) ≤ τ * C * W := by
      calc _ ≤ τ * h * (1 * (C * s ^ 2)) := by gcongr
        _ = _ := by rw [hW]; ring
    have a5 : (1 / v' + τ) * (2 * ε₂) * W ≤ (2 * r + 1) * (2 * ε₂) * W := by gcongr
    have a6 : κ * h * s ^ 2 ≤ τ * W := by rw [hW, mul_assoc]; gcongr
    have a7 : -ET ≤ h * M + τ * C * W + (2 * r + 1) * (2 * ε₂) * W + τ * W := by linarith
    calc _ = r * -ET := by ring
      _ ≤ r * (h * M + τ * C * W + (2 * r + 1) * (2 * ε₂) * W + τ * W) := by gcongr
      _ = _ := by ring
  have t2 : C' * s ^ 2 * m₁ ≤ C' * κ * W := by
    calc _ ≤ C' * s ^ 2 * (κ * h) := by gcongr
      _ = _ := by rw [hW]; ring
  have t3 : r * (V * E) ≤ 120 * r ^ 3 * G / e * ε₂ * W := by
    calc _ ≤ r * (3 * (10 * r * (2 * r * h) / e) * (G * s) * (2 * ε₂ * s)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hV.trans (by gcongr)) hE E0 (by positivity)) r0.le
      _ = _ := by rw [hW]; field_simp; ring
  have t4 : (16 * β * (2 * r * h) + 4 * (2 * r * h) * m₁ + 4 * (2 * r * h) * m₂ + 2 * δ) * (√M * x) ≤ (64 * r ^ 2 * (1 + G) * G ^ 2 + 30 * r * G ^ 2) * κ * W := by
    have b1 : 16 * β * (2 * r * h) + 4 * (2 * r * h) * m₁ + 4 * (2 * r * h) * m₂ + 2 * δ ≤ (64 * r ^ 2 * (1 + G) + 30 * r) * κ * h := by
      have c1 : 16 * β * (2 * r * h) ≤ 16 * (2 * r * (1 + G) * κ) * (2 * r * h) := by gcongr
      have c2 : 4 * (2 * r * h) * m₁ ≤ 4 * (2 * r * h) * κ := by gcongr
      have c3 : 4 * (2 * r * h) * m₂ ≤ 4 * (2 * r * h) * (2 * κ) := by gcongr; linarith
      have : 0 ≤ r * κ * h := by positivity
      linarith
    calc _ ≤ (64 * r ^ 2 * (1 + G) + 30 * r) * κ * h * ((G * s) * (G * s)) :=
          mul_le_mul b1 (mul_le_mul hM' hx x0 (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [hW]; ring
  have k1' := mul_le_mul_of_nonneg_right k1 W0.le
  have k2' := mul_le_mul_of_nonneg_right k2 W0.le
  have k4' := mul_le_mul_of_nonneg_right k4 W0.le
  have fin : r * h * X ≤ r * h * (M + e * s ^ 2) := by
    have : 3 * (e * W) ≤ r * (e * W) := by gcongr
    have e1 : r * h * (M + e * s ^ 2) = r * h * M + r * (e * W) := by rw [hW]; ring
    have : 0 < e * W := by positivity
    rw [e1]; linarith
  exact le_of_mul_le_mul_left fin (by positivity)

set_option maxHeartbeats 1000000 in
/-- **(Step)** for a clip `L` with `L ≥ D₀ S`, `b L H ≤ κ`, `b L ≤ κ h m`, `U(L) ≤ κ h S² W₀`. -/
theorem step_core (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ ε : ℝ, 0 < ε → ∃ (D₀ : ℕ) (κ η₀ : ℝ), 0 < κ ∧ κ ≤ 1 ∧ 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → ∀ L : ℕ, D₀ * transition r m d K F δ₀ ≤ L →
      (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ κ → (((r - 1) * L : ℕ) : ℝ) ≤ κ * (h * m) →
      upper m d K F L / weight n d m K ≤ κ * h * (transition r m d K F δ₀ : ℝ) ^ 2 →
      ∃ a b : ℕ, a ≤ m ∧ m + b ≤ n ∧
        normSq (fun x => proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K) x - slab m a b x) ≤ ε * (transition r m d K F δ₀ : ℝ) ^ 2 := by
  obtain ⟨δ₁, d1, P⟩ := Cut.predict hr
  obtain ⟨δ₂, d2, M⟩ := Cut.moments hr
  obtain ⟨C, C0, P⟩ := P 1 le_rfl
  obtain ⟨C₈, C80, M⟩ := M 1 le_rfl 7
  refine ⟨min δ₁ δ₂, lt_min d1 d2, fun δ₀ δ0 hδ ε ε0 => ?_⟩
  obtain ⟨_, η₁, _, h10, M⟩ := M δ₀ δ0 (hδ.trans (min_le_right _ _))
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = min (1 / 8) (ε / (1 + 4 * C)) := ⟨_, rfl⟩
  have e0 : 0 < e := he ▸ lt_min (by norm_num) (by positivity)
  have e8 : e ≤ 1 / 8 := he ▸ min_le_left _ _
  have eε : e * (1 + 4 * C) ≤ ε := by rw [← le_div_iff₀ (by positivity), he]; exact min_le_right _ _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + C₈ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * √C := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have Q1 : 1 ≤ Q := by linarith only [hQ, C80]
  have Q8 : C₈ ≤ Q ^ 2 := by rw [hQ]; nlinarith only [C80, sq_nonneg C₈]
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 ^ 17 * (r : ℝ) ^ 5 * (1 + √(r ^ 5 * (3 / 2 * Q))) ^ 2 := ⟨_, rfl⟩
  have C'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨τ, ε₂, κ, τ0, τ1, ε20, ε21, κ0, κ1, k1, k2, k3, k4⟩ := constants r hr C0.le G0 C'0 e0
  obtain ⟨η₃, h30, TS⟩ := Cut.trans_spec hr δ0 one_pos le_rfl
  obtain ⟨D₀, η₂, D1, h20, P⟩ := P δ₀ δ0 (hδ.trans (min_le_left _ _)) (ε₂ ^ 2) (by positivity)
  refine ⟨D₀, κ, min κ (min η₁ (min η₂ η₃)), κ0, κ1, lt_min κ0 (lt_min h10 (lt_min h20 h30)), fun {n t u d m K h η F} c hη L hL hLH hLm hU => ?_⟩
  have ηκ : η ≤ κ := hη.trans (min_le_left _ _)
  have η0 := c.η0; have hh := c.hh; have m0 := c.m0'; have H0 := c.HH0; have N0 := c.N0'
  have S1 := (TS c (hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).1
  obtain ⟨S, hS⟩ : ∃ S, S = transition r m d K F δ₀ := ⟨_, rfl⟩
  rw [← hS] at S1 hL hU ⊢
  have s1 : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have SL : S ≤ L := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hL
  have LB : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by omega)
  have sL : (S : ℝ) ≤ ((r - 1) * L : ℕ) := by exact_mod_cast SL.trans LB
  have SH : (S : ℝ) * HH h m ≤ κ := le_trans (by gcongr) hLH
  obtain ⟨M8, _⟩ := M c (hη.trans ((min_le_right _ _).trans (min_le_left _ _))) L (hS ▸ SL) (hLH.trans κ1)
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, g = proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K) := ⟨_, rfl⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := P c (hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) L (hS ▸ hL) (hLH.trans κ1) g hg
  rw [← hS] at M8 p3 p4 p5 p6
  have κe : ∀ A : ℝ, 0 ≤ A → A ≤ C' + 200 * r ^ 3 + 64 * r ^ 2 * (1 + G) * G ^ 2 + 30 * r * G ^ 2 + 40 * r ^ 2 * (1 + G) + 25 * r ^ 2 * (C + 1) → A * κ ≤ e / 2 :=
    fun A _ hA => le_trans (by gcongr) k4
  have q1 : 0 ≤ 64 * (r : ℝ) ^ 2 * (1 + G) * G ^ 2 := by positivity
  have q2 : 0 ≤ 30 * (r : ℝ) * G ^ 2 := by positivity
  have q3 : 0 ≤ 40 * (r : ℝ) ^ 2 * (1 + G) := by positivity
  have q4 : 0 ≤ 25 * (r : ℝ) ^ 2 * (C + 1) := by positivity
  have q5 : 0 ≤ 200 * (r : ℝ) ^ 3 := by positivity
  have rη : 200 * (r : ℝ) ^ 3 * η ≤ 1 := by
    have := κe (200 * r ^ 3) q5 (by linarith only [q1, q2, q3, q4, q5, C'0])
    calc _ ≤ 200 * (r : ℝ) ^ 3 * κ := by gcongr
      _ ≤ 1 := by linarith only [this, e8]
  have rκ : 200 * (r : ℝ) ^ 3 * κ ≤ 1 := by have := κe (200 * r ^ 3) q5 (by linarith only [q1, q2, q3, q4, q5, C'0]); linarith only [this, e8]
  have r23 : (r : ℝ) ^ 2 ≤ r ^ 3 := by gcongr <;> [linarith only [r3]; norm_num]
  have r9 : (9 : ℝ) ≤ r ^ 2 := by nlinarith only [r3]
  have h1 : h ≤ 1 := c.hhη.trans (by linarith only [c.η1])
  have hκτ : κ ≤ τ := by nlinarith only [k3, r9, κ0]
  have L1 : 1 ≤ L := S1.trans SL
  have fr := c.frame rη L1 (by
    calc _ ≤ κ * (h * m) * (200 * r ^ 2) := by gcongr
      _ = (200 * r ^ 2 * κ) * h * m := by ring
      _ ≤ (200 * r ^ 3 * κ) * 1 * m := by gcongr
      _ ≤ 1 * 1 * m := by gcongr
      _ = m := by ring)
  have LK : (r - 1) * L ≤ K := by
    have := fr.hK
    have : 1 * ((r - 1) * L + r) ≤ (r + 2) * ((r - 1) * L + r) := Nat.mul_le_mul_right _ (by omega)
    omega
  have t2 : 2 ≤ t := by
    by_contra hcon
    have : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
    have a1 := c.t_ge
    have a2 := c.large
    have a3 : η ≤ 1 / 300 := c.η1
    have a4 : (0 : ℝ) < h * m := by positivity
    have a5 : 300 ≤ h * m := by nlinarith only [a2, a3, a4]
    have : (1 - 1 / 300) * (3 * (h * m)) ≤ (1 - η) * (r * h) * m := by
      calc _ ≤ (1 - η) * (r * (h * m)) := by gcongr <;> linarith only [a3, r3]
        _ = _ := by ring
    linarith only [this, a1, a5, ‹(t : ℝ) ≤ 1›]
  -- the prediction
  obtain ⟨ET, hET⟩ : ∃ ET, ET = avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) := ⟨_, rfl⟩
  have ET1 : |ET| ≤ ε₂ * S := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hET]; exact p5
  have E2 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - ET - lin g (chain m d σ K)) ^ 2) ≤ (2 * ε₂ * S) ^ 2 := by
    calc _ ≤ avg n m (fun σ => 2 * ((cutoff r m d K L F σ : ℝ) - lin g (chain m d σ K)) ^ 2 + 2 * ET ^ 2) := avg_mono fun σ _ => by
          nlinarith only [sq_nonneg ((cutoff r m d K L F σ : ℝ) - lin g (chain m d σ K) + ET)]
      _ = 2 * avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin g (chain m d σ K)) ^ 2) + 2 * ET ^ 2 := by rw [avg_add, avg_mul, avg_const]
      _ ≤ 2 * (ε₂ ^ 2 * S ^ 2) + 2 * (ε₂ ^ 2 * S ^ 2) := by rw [hET]; gcongr
      _ = _ := by ring
  have T2 : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) ≤ v r * normSq g + ε₂ * S ^ 2 := by
    have := (abs_le.mp p6).2
    have h2 : ε₂ ^ 2 * (S : ℝ) ^ 2 ≤ ε₂ * S ^ 2 := by gcongr; nlinarith only [ε20, ε21]
    linarith only [this, h2]
  have v0 := v_pos r3; have v1 := v_le_one r3
  have M0 : 0 ≤ normSq g := sum_nonneg fun _ _ => sq_nonneg _
  -- the vector
  have N1 : normSq (cap m e g) ≤ 4 * (C * S ^ 2) := (cap_normSq m (by linarith only [e8]) g).trans (by linarith only [p3])
  have rt : √(4 * (C * (S : ℝ) ^ 2)) = G * S := by
    rw [hG, show 4 * (C * (S : ℝ) ^ 2) = (2 * √C * S) ^ 2 by rw [mul_pow, mul_pow, Real.sq_sqrt C0.le]; ring]
    exact Real.sqrt_sq (by positivity)
  have G1 : √(normSq (cap m e g)) ≤ G * S := rt ▸ Real.sqrt_le_sqrt N1
  have G2 : √(normSq g) ≤ G * S := rt ▸ Real.sqrt_le_sqrt (p3.trans (by linarith only [show 0 ≤ C * (S : ℝ) ^ 2 by positivity]))
  have mil := c.mildly (φ := cap m e g) e0 (by linarith only [e8]) s1 G0 (fun x hx => by rw [cap_eq]; rw [ite_eq_left hx]; exact min_le_left _ _)
    (fun x hx => by rw [cap_eq]; rw [ite_eq_right hx]; exact le_trans (by linarith only) (le_max_left _ _)) G1 (by
      have := κe _ q3 (by linarith only [q1, q2, q3, q4, q5, C'0])
      calc _ = 40 * r ^ 2 * (1 + G) * (S * HH h m) := by ring
        _ ≤ 40 * r ^ 2 * (1 + G) * κ := by gcongr
        _ ≤ e := by linarith only [this, e0])
  -- (10.1)
  obtain ⟨f, hf⟩ : ∃ f, f = Test.ofFamily m d K ((r - 1) * L) L F c.shifted := ⟨_, rfl⟩
  have fc : f.cut = cutoff r m d K L F := by rw [hf]; exact Test.cut_ofFamily r m d K L F c.shifted
  obtain ⟨n1, n2, n3, n4, n5⟩ := c.design_near
  have mn := c.mn
  have fmn := fr.mn
  have rep2 : (range 2) ⊆ range r := range_subset_range.mpr (by omega)
  have H := Test.tilt_le fr f t2 rep2 (card_range 2) mil p1 (S := S) (Q := Q) (E₂ := (2 * ε₂ * S) ^ 2) (ε := 0) s1 (by linarith only [Q1]) (by
      rw [fc]
      have e8 : ∀ σ, (cutoff r m d K L F σ : ℝ) ^ 8 = |(cutoff r m d K L F σ : ℝ)| ^ (7 + 1) := fun σ => (Even.pow_abs (by decide) _).symm
      rw [avg_congr fun σ _ => e8 σ]
      refine M8.trans ?_
      exact mul_le_mul_of_nonneg_right Q8 (by positivity)) (by rw [fc, ← hET]; exact E2)
    (by rw [hf]; exact c.no_exc (by omega) (by have := fr.hm; omega) ⟨0, by omega, by simp⟩ _) n1 n2
  rw [fc, ← hET] at H
  have dr := c.drift τ0 τ1 κ0 k3 (le_trans (by gcongr) k3) hLm (le_trans (by gcongr; exact c.h_le_HH) hLH) LK
  have TT : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) = avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) + ET := by
    rw [hET, ← avg_add]; exact avg_congr fun σ _ => by ring
  rw [TT, ← hET] at dr
  have V1 : √(5 * (10 * r * (2 * r * h) / e) ^ 2 * normSq (cap m e g)) ≤ 3 * (10 * r * (2 * r * h) / e) * √(normSq (cap m e g)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have sum : ∑ x, cap m e g x * g x ≤ normSq g + e * S ^ 2 := by
    refine core_sum (r := r) (C := C) (G := G) (C' := C') (τ := τ) (ε₂ := ε₂) (κ := κ) (h := h) (x := √(normSq (cap m e g))) (U := upper m d K F L / weight n d m K)
      (m₁ := 1 / m) (m₂ := 1 / (n - m : ℕ)) (ET := ET) (V := √(5 * (10 * r * (2 * r * h) / e) ^ 2 * normSq (cap m e g))) (E := √((2 * ε₂ * S) ^ 2)) (v' := v r)
      (β := 2 * r * (1 + G) * (S * HH h m)) (δ := 2 * r * η * h)
      r3 G0 C'0 e0 τ0 τ1 ε20 ε21 κ0 hκτ hh s1 k1 k2 (κe _ (by positivity) (by linarith only [q1, q2, q3, q4, q5, C'0])) M0 p3 v0 v1 (v_inv_le r3) G1 (by positivity) G2 hU ET1 T2 dr
      (n3.trans (by gcongr)) (n4.trans ηκ) (by positivity) n5 V1 (by positivity) (Real.sqrt_sq (by positivity)).le (by positivity) (by gcongr) (by gcongr) (H.trans (le_of_eq ?_))
    rw [hC']; push_cast; ring
  -- Lemma 32
  have lab : ∀ x : Fin n, (if x.val < m then g x else -g x) ≤ 1 + e := fun x => by
    have l := f.label_le fr x
    rw [fc] at l
    unfold yOf at l
    rw [← hg] at l
    refine l.trans ?_
    have T3 : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) ≤ (C + 1) * S ^ 2 := by
      calc _ ≤ v r * normSq g + ε₂ * S ^ 2 := T2
        _ ≤ 1 * (C * S ^ 2) + 1 * S ^ 2 := by gcongr
        _ = _ := by ring
    have sz : (m : ℝ) ≤ 2 * (szOf n m x : ℕ) := by
      unfold szOf; split
      · linarith only [m0]
      · rw [c.N_cast]; nlinarith only [c.hN, c.η1, m0]
    have sz0 : (0 : ℝ) < (szOf n m x : ℕ) := by linarith only [sz, m0]
    have Sm : (S : ℝ) ^ 2 ≤ κ * κ * m := by
      have a1 : 1 ≤ HH h m * √(m : ℝ) := by have := c.P_le_HH; rwa [div_le_iff₀ c.P0] at this
      have a2 : (S : ℝ) ≤ κ * √(m : ℝ) := by
        calc (S : ℝ) = S * 1 := (mul_one _).symm
          _ ≤ S * (HH h m * √(m : ℝ)) := by gcongr
          _ = S * HH h m * √(m : ℝ) := by ring
          _ ≤ _ := by gcongr
      calc (S : ℝ) ^ 2 ≤ (κ * √(m : ℝ)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt m0.le]; ring
    have := κe _ q4 (by linarith only [q1, q2, q3, q4, q5, C'0])
    have : 25 * r ^ 2 * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) / (szOf n m x : ℕ) ≤ e := by
      rw [div_le_iff₀ sz0]
      calc _ ≤ 25 * (r : ℝ) ^ 2 * ((C + 1) * (κ * κ * m)) := by gcongr; exact T3.trans (by gcongr)
        _ = (25 * r ^ 2 * (C + 1) * κ) * κ * m := by ring
        _ ≤ (e / 2) * 1 * (2 * (szOf n m x : ℕ)) := by gcongr
        _ = _ := by ring
    linarith only [this]
  obtain ⟨a, b, a1, a2, a3⟩ := step_of_sum mn p2 e0 e8 p3 lab sum
  rw [hg] at a3
  exact ⟨a, b, a1, a2, a3.trans (by gcongr)⟩

end Last
