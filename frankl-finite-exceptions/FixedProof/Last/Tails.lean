module

public import FixedProof.Last.ChargeE

@[expose] public section

/-! Lemma 29, first part: the transition width and the recursion `A(b² s) ≤ C A(s)^{1.06}`, `A(s) = U(s) / (s W₀)`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- comparability constant for offsets up to `1 / H` -/
noncomputable def E₀ (r : ℕ) : ℝ := Real.exp (2000 * r ^ 2)
theorem E₀_pos : 0 < E₀ r := Real.exp_pos _
theorem E₀_one : 1 ≤ E₀ r := Real.one_le_exp (by positivity)

/-- a superlinear recursion decays doubly exponentially -/
theorem iterate_decay {C : ℝ} (hC : 1 ≤ C) {a : ℕ → ℝ} {I : ℕ} (h0 : ∀ i, 0 ≤ a i) (h1 : C ^ (1 / 0.06 : ℝ) * a 0 ≤ Real.exp (-1))
    (h2 : ∀ i < I, a i ≤ 1 → a (i + 1) ≤ C * a i ^ (1.06 : ℝ)) : ∀ i ≤ I, a i ≤ Real.exp (-(1.06 : ℝ) ^ i) := by
  have D1 : 1 ≤ C ^ (1 / 0.06 : ℝ) := Real.one_le_rpow hC (by norm_num)
  have D0 : 0 < C ^ (1 / 0.06 : ℝ) := by linarith
  have key : ∀ i ≤ I, C ^ (1 / 0.06 : ℝ) * a i ≤ Real.exp (-(1.06 : ℝ) ^ i) := fun i => by
    induction i with
    | zero => intro _; simpa using h1
    | succ i ih =>
      intro hi
      have g := ih (by omega)
      have g1 : a i ≤ 1 := by
        have e1 : a i ≤ C ^ (1 / 0.06 : ℝ) * a i := le_mul_of_one_le_left (h0 i) D1
        have e2 : Real.exp (-(1.06 : ℝ) ^ i) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        linarith
      have e : C ^ (1 / 0.06 : ℝ) * C = (C ^ (1 / 0.06 : ℝ)) ^ (1.06 : ℝ) := by
        have C0 : 0 < C := by linarith
        rw [← Real.rpow_mul C0.le]; nth_rw 2 [← Real.rpow_one C]
        rw [← Real.rpow_add C0]; norm_num
      calc C ^ (1 / 0.06 : ℝ) * a (i + 1) ≤ C ^ (1 / 0.06 : ℝ) * (C * a i ^ (1.06 : ℝ)) := by gcongr; exact h2 i (by omega) g1
        _ = (C ^ (1 / 0.06 : ℝ) * a i) ^ (1.06 : ℝ) := by rw [← mul_assoc, e, Real.mul_rpow D0.le (h0 i)]
        _ ≤ Real.exp (-(1.06 : ℝ) ^ i) ^ (1.06 : ℝ) := by have := h0 i; gcongr
        _ = _ := by rw [← Real.exp_mul, pow_succ]; ring_nf
  exact fun i hi => (le_mul_of_one_le_left (h0 i) D1).trans (key i hi)

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem near_hη (hs : 1000000 * r * η ≤ 1) : 32 * r * 1 * η ≤ 1 := by
  have : 0 ≤ r * η := by have := c.η0; positivity
  linarith

/-- weights up to offset `1 / H` -/
theorem near_one (hs : 1000000 * r * η ≤ 1) {j : ℕ} (hj : j * HH h m ≤ 1) {a : ℕ} (ha : a = K + j ∨ a = K - j) :
    weight n d m K ≤ E₀ r * weight n d m a ∧ weight n d m a ≤ E₀ r * weight n d m K := by
  have := c.weight_near le_rfl (c.near_hη hs) hj ha
  rw [one_pow, mul_one] at this
  refine ⟨?_, this.2.1⟩
  have h1 := this.1
  rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1

/-- `U(s)` controls `p_j` -/
theorem upper_pj (hs : 1000000 * r * η ≤ 1) {s j : ℕ} (hsj : s ≤ j) (hj : j * HH h m ≤ 1) :
    ((j : ℝ) - s) * (weight n d m K * acc m d F (K + j)) ≤ E₀ r * upper m d K F s := by
  have H0 := c.HH0
  have hKd := (c.log_near le_rfl (c.near_hη hs) hj).2.1
  have p0 := acc_nonneg (m := m) (d := d) F (K + j)
  rw [upper_sum c.hKd]
  have h1 : ((Ioc s j).card : ℝ) = (j : ℝ) - s := by rw [Nat.card_Ioc, Nat.cast_sub hsj]
  rw [← h1, ← nsmul_eq_mul]
  calc _ ≤ ∑ i ∈ Ioc s j, E₀ r * up m d K F i := card_nsmul_le_sum _ _ _ fun i hi => by
        rw [mem_Ioc] at hi
        have h2 := (c.near_one hs (j := i) (le_trans (by gcongr; exact hi.2) hj) (.inl rfl)).1
        have h3 : acc m d F (K + j) ≤ acc m d F (K + i) := c.acc_anti (by omega)
        unfold up; rw [← mul_assoc]
        exact mul_le_mul h2 h3 p0 (mul_nonneg E₀_pos.le (weight_nonneg _ _ _ _))
    _ = E₀ r * ∑ i ∈ Ioc s j, up m d K F i := by rw [mul_sum]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ E₀_pos.le
      exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega)) fun _ _ _ => up_nonneg _

/-- `Λ(s)` controls `d_l` -/
theorem lower_dl' (hs : 1000000 * r * η ≤ 1) {s l : ℕ} (hsl : s ≤ l) (hl : l * HH h m ≤ 1) :
    ((l : ℝ) - s) * (weight n d m K * (1 - acc m d F (K - l))) ≤ E₀ r * lower m d K F s := by
  have g := c.lower_dl le_rfl (c.near_hη hs) hsl hl
  have w0 := c.W0
  have e0 : 0 ≤ 1 - acc m d F (K - l) := by linarith [acc_le_one (m := m) (d := d) F (K - l)]
  rw [one_pow, mul_one, Real.exp_neg] at g
  have E := E₀_pos (r := r)
  change _ * ((E₀ r)⁻¹ * _ * _) ≤ _ at g
  calc _ ≤ ((l : ℝ) + 1 - s) * (weight n d m K * (1 - acc m d F (K - l))) := by gcongr; linarith
    _ = E₀ r * (((l : ℝ) + 1 - s) * ((E₀ r)⁻¹ * weight n d m K * (1 - acc m d F (K - l)))) := by field_simp
    _ ≤ _ := by gcongr

/-- the recursion -/
theorem step {C : ℝ} (hC : 0 < C) (hs : 1000000 * r * η ≤ 1)
    (H : ∀ s : ℕ, s * HH h m ≤ 1 / 2 → upper m d K F ((r - 1) * s) ≤
      C * (√(acc m d F (K + ((r - 1) * s + 1))) + (lower m d K F s / below n d m K) ^ (0.06 : ℝ)) * lower m d K F s)
    {s : ℕ} (hs1 : 1 ≤ s) (hsH : (((r - 1) * ((r - 1) * s) : ℕ) : ℝ) * HH h m ≤ 1)
    (ha : upper m d K F s / (s * weight n d m K) ≤ 1) :
    upper m d K F ((r - 1) * ((r - 1) * s)) / (((r - 1) * ((r - 1) * s) : ℕ) * weight n d m K) ≤
      2 * C * E₀ r * (upper m d K F s / (s * weight n d m K)) ^ (1.06 : ℝ) := by
  have hr := c.hr; have H0 := c.HH0; have w0 := c.W0; have E := E₀_pos (r := r); have E1 := E₀_one (r := r)
  have B0 := c.below_pos hs
  have U0 := upper_nonneg (F := F) (m := m) c.hKd s
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs1
  obtain ⟨b, hb⟩ : ∃ b, b = r - 1 := ⟨_, rfl⟩
  have b2 : 2 ≤ b := by omega
  rw [← hb] at hsH ⊢
  have hbs : 2 * (b * s) ≤ b * (b * s) := Nat.mul_le_mul_right _ b2
  have hss : 2 * s ≤ b * s := Nat.mul_le_mul_right _ b2
  obtain ⟨a, haa⟩ : ∃ a, a = upper m d K F s / (s * weight n d m K) := ⟨_, rfl⟩
  have Ua : upper m d K F s = a * (s * weight n d m K) := by rw [haa]; field_simp
  rw [← haa] at ha ⊢
  have a0 : 0 ≤ a := by rw [haa]; positivity
  have g := H (b * s) (by
    have : (2 : ℝ) * ((b * s : ℕ) : ℝ) ≤ ((b * (b * s) : ℕ) : ℝ) := by exact_mod_cast hbs
    nlinarith)
  rw [← hb] at g
  have g1 := c.charge s
  rw [← hb] at g1
  -- the acceptance term
  have p1 : acc m d F (K + (b * (b * s) + 1)) ≤ E₀ r * a := by
    have k := c.upper_pj (F := F) hs (s := s) (j := b * (b * s)) (by omega) hsH
    have k1 : (s : ℝ) ≤ ((b * (b * s) : ℕ) : ℝ) - s := by
      have : 2 * s ≤ b * (b * s) := by omega
      have : (2 : ℝ) * s ≤ ((b * (b * s) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have p0 := acc_nonneg (m := m) (d := d) F (K + b * (b * s))
    have k2 : s * weight n d m K * acc m d F (K + b * (b * s)) ≤ s * weight n d m K * (E₀ r * a) := by
      calc _ = (s : ℝ) * (weight n d m K * acc m d F (K + b * (b * s))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right k1 (mul_nonneg w0.le p0)
        _ ≤ _ := k
        _ = _ := by rw [Ua]; ring
    exact (c.acc_anti (by omega)).trans (le_of_mul_le_mul_left k2 (by positivity))
  have p2 : lower m d K F (b * s) / below n d m K ≤ E₀ r * a := by
    rw [div_le_iff₀ B0]
    have k1 := c.below_ge hs
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at k1
    change _ ≤ E₀ r * _ at k1
    have k2 : (s : ℝ) * HH h m ≤ 1 := le_trans (by gcongr; omega) hsH
    calc _ ≤ a * (s * weight n d m K) := g1.trans_eq Ua
      _ = a * (s * HH h m) * (weight n d m K / HH h m) := by field_simp
      _ ≤ a * 1 * (weight n d m K / HH h m) := by gcongr
      _ ≤ a * 1 * (E₀ r * below n d m K) := by gcongr
      _ = _ := by ring
  have q0 : 0 ≤ lower m d K F (b * s) / below n d m K := div_nonneg (lower_nonneg c.hKd _) B0.le
  have pw : ∀ e : ℝ, 0.06 ≤ e → e ≤ 1 → (E₀ r * a) ^ e ≤ E₀ r * a ^ (0.06 : ℝ) := fun e h1 h2 => by
    rw [Real.mul_rpow E.le a0]
    have : E₀ r ^ e ≤ E₀ r := by nth_rw 2 [← Real.rpow_one (E₀ r)]; exact Real.rpow_le_rpow_of_exponent_le E1 h2
    have h3 : a ^ e ≤ a ^ (0.06 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' a0 ha (by norm_num) h1
    gcongr
  have q1 : √(acc m d F (K + (b * (b * s) + 1))) ≤ E₀ r * a ^ (0.06 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow (acc_nonneg _ _) p1 (by norm_num)).trans (pw _ (by norm_num) (by norm_num))
  have q2 : (lower m d K F (b * s) / below n d m K) ^ (0.06 : ℝ) ≤ E₀ r * a ^ (0.06 : ℝ) :=
    (Real.rpow_le_rpow q0 p2 (by norm_num)).trans (pw _ le_rfl (by norm_num))
  have a6 : 0 ≤ a ^ (0.06 : ℝ) := by positivity
  have L0 := lower_nonneg (F := F) (m := m) c.hKd (b * s)
  have fin : upper m d K F (b * (b * s)) ≤ 2 * C * E₀ r * a ^ (1.06 : ℝ) * (s * weight n d m K) := by
    calc _ ≤ _ := g
      _ ≤ C * (E₀ r * a ^ (0.06 : ℝ) + E₀ r * a ^ (0.06 : ℝ)) * (a * (s * weight n d m K)) := by
        rw [← Ua]; gcongr
      _ = 2 * C * E₀ r * (a ^ (0.06 : ℝ) * a) * (s * weight n d m K) := by ring
      _ = _ := by
        congr 2; nth_rw 2 [← Real.rpow_one a]
        rw [← Real.rpow_add' a0 (by norm_num)]; norm_num
  have b0 : (0 : ℝ) < ((b * (b * s) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b * (b * s))
  rw [div_le_iff₀ (by positivity)]
  refine fin.trans ?_
  gcongr
  omega

omit c in
/-- the transition width exists and is small compared with `1 / H` -/
theorem trans_spec (hr : 3 ≤ r) {δ₀ κ : ℝ} (hδ : 0 < δ₀) (hκ : 0 < κ) (hκ1 : κ ≤ 1) : ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ →
      1 ≤ transition r m d K F δ₀ ∧ acc m d F (K + ((r - 1) * transition r m d K F δ₀ + 1)) ≤ δ₀ ∧
      transition r m d K F δ₀ * HH h m ≤ κ ∧
      ∀ s, 1 ≤ s → s < transition r m d K F δ₀ → δ₀ < acc m d F (K + ((r - 1) * s + 1)) := by
  have E := E₀_pos (r := r)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨η₀, h0, hη⟩ := exists_small r (2 * r / κ + 12 * E₀ r * E₀ r * r / (κ * δ₀)) (by positivity)
  refine ⟨η₀, h0, fun {n t u d m K h η F} c hle => ?_⟩
  obtain ⟨a1, -, -, a4⟩ := hη η c.η0 hle
  have η0 := c.η0; have H0 := c.HH0; have w0 := c.W0
  have a5 : 2 * r / κ * η ≤ 1 := by
    have : 0 ≤ 12 * E₀ r * E₀ r * r / (κ * δ₀) * η := by positivity
    linarith
  have a6 : 12 * E₀ r * E₀ r * r / (κ * δ₀) * η ≤ 1 := by
    have : 0 ≤ 2 * r / κ * η := by positivity
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊κ / (r * HH h m)⌋₊ := ⟨_, rfl⟩
  have s1 : 1 ≤ s := by
    rw [hs, Nat.one_le_floor_iff, le_div_iff₀ (by positivity), one_mul]
    rw [div_mul_eq_mul_div, div_le_one hκ] at a5
    calc r * HH h m ≤ r * (2 * η) := by gcongr; exact c.HH_le
      _ ≤ κ := by linarith
  have s2 : (s : ℝ) ≤ κ / (r * HH h m) := hs ▸ Nat.floor_le (by positivity)
  have s3 : κ / (r * HH h m) < s + 1 := hs ▸ Nat.lt_floor_add_one _
  have j1 : (((r - 1) * s + 1 : ℕ) : ℝ) * HH h m ≤ κ := by
    have : (r - 1) * s + 1 ≤ r * s := by
      obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, add_mul]; omega
    calc (((r - 1) * s + 1 : ℕ) : ℝ) * HH h m ≤ ((r * s : ℕ) : ℝ) * HH h m := by gcongr
      _ = r * HH h m * s := by push_cast; ring
      _ ≤ r * HH h m * (κ / (r * HH h m)) := by gcongr
      _ = _ := by field_simp
  have j2 : κ / r ≤ (((r - 1) * s + 1 : ℕ) : ℝ) * HH h m := by
    have : (s : ℝ) + 1 ≤ ((r - 1) * s + 1 : ℕ) := by
      have := Nat.le_mul_of_pos_left s (by omega : 0 < r - 1); exact_mod_cast (by omega : s + 1 ≤ (r - 1) * s + 1)
    calc κ / r = κ / (r * HH h m) * HH h m := by field_simp
      _ ≤ _ := by gcongr; linarith
  have mem : s ∈ {s : ℕ | 1 ≤ s ∧ acc m d F (K + ((r - 1) * s + 1)) ≤ δ₀} := by
    refine ⟨s1, ?_⟩
    have g := (c.upper_pj (F := F) a1 (Nat.zero_le ((r - 1) * s + 1)) (j1.trans hκ1)).trans
      (mul_le_mul_of_nonneg_left (c.close_upper.trans (mul_le_mul_of_nonneg_left (c.below_le a1) η0.le)) E.le)
    set j := (r - 1) * s + 1
    set p := acc m d F (K + j)
    have p0 : 0 ≤ p := acc_nonneg _ _
    have g1 : κ / r * p ≤ 12 * E₀ r * η := by
      have : weight n d m K * (κ / r * p) ≤ weight n d m K * (12 * E₀ r * η) := by
        calc weight n d m K * (κ / r * p) ≤ weight n d m K * ((j : ℝ) * HH h m * p) := by gcongr
          _ = HH h m * (((j : ℝ) - (0 : ℕ)) * (weight n d m K * p)) := by push_cast; ring
          _ ≤ HH h m * (E₀ r * (η * (12 * (weight n d m K / HH h m)))) := by gcongr
          _ = _ := by field_simp
      exact le_of_mul_le_mul_left this w0
    have E1 := E₀_one (r := r)
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at a6
    have : κ * p ≤ κ * δ₀ := by
      calc κ * p = r * (κ / r * p) := by field_simp
        _ ≤ r * (12 * E₀ r * η) := by gcongr
        _ = 12 * E₀ r * 1 * r * η := by ring
        _ ≤ 12 * E₀ r * E₀ r * r * η := by gcongr
        _ ≤ _ := a6
    exact le_of_mul_le_mul_left this hκ
  have T := Nat.sInf_mem ⟨s, mem⟩
  have T2 : transition r m d K F δ₀ ≤ s := Nat.sInf_le mem
  refine ⟨T.1, T.2, ?_, fun s' h1 h2 => ?_⟩
  · refine le_trans ?_ j1
    have := Nat.le_mul_of_pos_left s (by omega : 0 < r - 1)
    gcongr; omega
  · by_contra h; push Not at h
    exact absurd (Nat.sInf_le (show s' ∈ {s : ℕ | 1 ≤ s ∧ acc m d F (K + ((r - 1) * s + 1)) ≤ δ₀} from ⟨h1, h⟩)) (not_le.mpr h2)

end Cut
end Last
