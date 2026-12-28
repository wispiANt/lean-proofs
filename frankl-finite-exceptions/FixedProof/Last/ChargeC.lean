module

public import FixedProof.Last.Partner

@[expose] public section

/-! Lemma 28 (c), the parts: the near sum, the exponential bound (8.2) when `h √m` is large. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem K_le_m : K ≤ m := by have := c.hm; have := c.hr; nlinarith

/-- `1 / η² ≤ m` -/
theorem m_sq : 1 ≤ η ^ 2 * m := by
  have h1 := c.large; have h2 := c.η0; have h3 := c.hhη; have h4 := c.m0'
  calc (1 : ℝ) ≤ η * (h * m) := h1
    _ ≤ η * (η * m) := by gcongr
    _ = _ := by ring

/-- the offsets `b s < j ≤ b L` -/
theorem near_sum {s L : ℕ} {B : ℝ} (hsL : s ≤ L) (hB : 0 ≤ B) (hL : (((r - 1) * L : ℕ) : ℝ) ≤ m / (8000 * r))
    (hW : ∀ l, s ≤ l → l < L → ∀ i, 1 ≤ i → i ≤ r - 1 → weight n d m (K + ((r - 1) * l + i)) ≤ B * weight n d m (K - l)) :
    ∑ j ∈ Ioc ((r - 1) * s) ((r - 1) * L), up m d K F j ≤
      4 * r ^ 3 * B * √(acc m d F (K + ((r - 1) * s + 1))) * lower m d K F s := by
  have hr := c.hr
  have r3 := c.r3
  obtain ⟨p, hp⟩ : ∃ p, p = acc m d F (K + ((r - 1) * s + 1)) := ⟨_, rfl⟩
  rw [← hp]
  have h1 := sum_blocks (b := r - 1) (by omega) hsL (up m d K F) (fun l => 4 * r ^ 2 * B * √p * dn m d K F l) (fun l a1 a2 i a3 a4 => by
    have hle : (r - 1) * l + i ≤ (r - 1) * L := by
      calc (r - 1) * l + i ≤ (r - 1) * l + (r - 1) := by omega
        _ = (r - 1) * (l + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ a2
    have hj : (((r - 1) * l + i : ℕ) : ℝ) ≤ m / (8000 * r) := le_trans (by exact_mod_cast hle) hL
    have s1 := c.square a3 a4 hj
    have s2 := hW l a1 a2 i a3 a4
    have s3 : acc m d F (K + ((r - 1) * l + i)) ≤ p := hp ▸ c.acc_anti (by
      have := Nat.mul_le_mul_left (r - 1) a1; omega)
    have e0 : 0 ≤ 1 - acc m d F (K - l) := by linarith [acc_le_one (m := m) (d := d) F (K - l)]
    have p0 := acc_nonneg (m := m) (d := d) F (K + ((r - 1) * l + i))
    have s4 : acc m d F (K + ((r - 1) * l + i)) ≤ √p * (4 * r ^ 2 * (1 - acc m d F (K - l))) := by
      rw [← Real.mul_self_sqrt p0]
      refine mul_le_mul (Real.sqrt_le_sqrt s3) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * r ^ 2 * (1 - acc m d F (K - l)))]
      exact Real.sqrt_le_sqrt (s1.trans (le_of_eq (by ring)))
    unfold up dn
    calc _ ≤ (B * weight n d m (K - l)) * (√p * (4 * r ^ 2 * (1 - acc m d F (K - l)))) :=
          mul_le_mul s2 s4 p0 (mul_nonneg hB (weight_nonneg _ _ _ _))
      _ = _ := by ring)
  refine h1.trans ?_
  rw [← mul_sum]
  have hLK : L ≤ K + 1 := by
    have : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by omega)
    have h2 := (c.sizes hL).2.2.1
    omega
  have h2 := lower_ge_sum (F := F) (m := m) c.hKd (s := s) hLK
  have h3 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
  have h4 := lower_nonneg (F := F) (m := m) c.hKd s
  have h5 : 0 ≤ ∑ l ∈ Ico s L, dn m d K F l := sum_nonneg fun _ _ => dn_nonneg _
  have h6 : 0 ≤ 4 * r ^ 2 * B * √p := by positivity
  calc _ ≤ (r : ℝ) * (4 * r ^ 2 * B * √p * lower m d K F s) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 h6) (mul_nonneg h6 h5) (by linarith)
    _ = _ := by ring

/-- a member of offset `-⌈1/h⌉` that is evenly spread -/
theorem has_partner (hη : 1200 * η ≤ 1) {l : ℕ} (hlK : l ≤ K) (hp : 1 / 2 ≤ acc m d F (K - l)) (hdl : d - K + l ≤ n - m) :
    ∃ G ∈ F, (G ∩ inside n m).card = K - l ∧ Spread n m (K / m) ((d - K) / (n - m : ℕ)) (h / 100) (50 / h) G := by
  have h0 := c.hh; have m0 := c.m0'; have h1 := c.large; have h2 := c.hhη; have h3 := c.hN; have η0 := c.η0
  have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast c.N0
  have hN : 1 / 2 * (m : ℝ) ≤ (n - m : ℕ) := by rw [c.N_cast]; nlinarith
  have big : ∀ M : ℝ, 1 / 2 * (m : ℝ) ≤ M → 1 / 2 * (1 + 6 / (h / 100 * M)) ≤ 1 := fun M hM => by
    have M0 : 0 < M := by linarith
    have : 6 / (h / 100 * M) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 1 ≤ η * (h * (2 * M)) := h1.trans (by gcongr; linarith)
      have e : η * (h * (2 * M)) = 1200 * η * (h * M / 600) := by ring
      have : 1200 * η * (h * M / 600) ≤ 1 * (h * M / 600) := by gcongr
      linarith
    linarith
  refine c.partner hlK (θ := 1 / 2) (by positivity) (by linarith) (by positivity) (by norm_num) (big _ (by linarith)) (big _ hN) ?_ hdl
  have e : -(8 * (1 / 2) * (h / 100) * (50 / h)) = -(2 : ℝ) := by field_simp; norm_num
  rw [e]
  have h4 : Real.exp (-(2 : ℝ)) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h5 := Real.exp_one_gt_d9
    have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h6]; nlinarith
  linarith

/-- (8.2) for `p_j`: if `h √m ≥ 100` then `p_j ≤ 2 exp (-2.5 ℓ₀ (j - 52 r / h))`, `ℓ₀ = 2 h / v` -/
theorem exp_bound (hη : 1200 * η ≤ 1) (hP : 100 ≤ h * √(m : ℝ)) {l : ℕ} (hl : (l : ℝ) ≤ 2 / h) (hlK : l ≤ K)
    (hp : 1 / 2 ≤ acc m d F (K - l)) (hdl : d - K + l ≤ n - m) {j : ℕ} (hjd : K + j ≤ d) (hjm : K + j ≤ m) :
    acc m d F (K + j) ≤ 2 * Real.exp (-(2.5 * (2 * h / v r) * (j - 52 * r / h))) := by
  have h0 := c.hh; have m0 := c.m0'; have h1 := c.large; have h2 := c.hhη; have h3 := c.hN; have η0 := c.η0
  have r3 := c.r3; have hv := v_pos r3
  have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast c.N0
  have hN : 99 / 100 * (m : ℝ) ≤ (n - m : ℕ) := by rw [c.N_cast]; nlinarith
  have hrh : 0 < r * h := by positivity
  have hrhη : r * h ≤ 1 / 100 := le_trans (by gcongr) c.hη
  obtain ⟨G, hG, hGl, hs⟩ := c.has_partner hη hlK hp hdl
  have triv : ∀ x : ℝ, x ≤ 0 → acc m d F (K + j) ≤ 2 * Real.exp (-x) := fun x hx => by
    have := Real.one_le_exp (by linarith : 0 ≤ -x)
    linarith [acc_le_one (m := m) (d := d) F (K + j)]
  by_cases ha' : (j : ℝ) - 52 * r / h ≤ 0
  · exact triv _ (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha')
  push Not at ha'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = j - (r - 1) * l - (r - 1) * (50 / h) := ⟨_, rfl⟩
  have haa : (j : ℝ) - 52 * r / h ≤ a := by
    rw [ha]
    have e : 52 * r / h = r * (2 / h) + r * (50 / h) := by ring
    have e1 : (r - 1) * (l : ℝ) ≤ r * (2 / h) := by gcongr; linarith
    have e2 : ((r : ℝ) - 1) * (50 / h) ≤ r * (50 / h) := by gcongr; linarith
    linarith
  have hsq : 10000 ≤ h ^ 2 * m := by
    calc (10000 : ℝ) = 100 ^ 2 := by norm_num
      _ ≤ (h * √(m : ℝ)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt m0.le]
  have slope : ∀ M x : ℝ, 99 / 100 * (m : ℝ) ≤ M → (1 - η) * (r * h) ≤ x →
      98 / 100 * (r * h) ≤ x - (r - 1) * (h / 100) - (r - 1) * (l + 50 / h) / M := fun M x hM hx => by
    have M0 : 0 < M := by linarith
    have e1 : (r - 1) * (l + 50 / h) / M ≤ 1 / 150 * (r * h) := by
      rw [div_le_iff₀ M0]
      have e3 : 1 / 150 * (r * h) * (99 / 100 * m) ≤ 1 / 150 * (r * h) * M := by gcongr
      refine le_trans ?_ e3
      calc (r - 1) * (l + 50 / h) ≤ r * (2 / h + 50 / h) := by gcongr; linarith
        _ = 52 * r / h := by ring
        _ ≤ _ := by
          rw [div_le_iff₀ h0]
          have : r * (1 / 150 * (99 / 100) * 10000) ≤ r * (1 / 150 * (99 / 100) * (h ^ 2 * m)) := by gcongr
          nlinarith
    have e2 : ((r : ℝ) - 1) * (h / 100) ≤ 1 / 100 * (r * h) := by nlinarith
    have e3 : η * (r * h) ≤ 1 / 1200 * (r * h) := by gcongr; linarith
    linarith
  have big : ∀ M : ℝ, 99 / 100 * (m : ℝ) ≤ M → 99 / 100 * (1 + 6 / (98 / 100 * (r * h) * M)) ≤ 1 := fun M hM => by
    have M0 : 0 < M := by linarith
    have : 6 / (98 / 100 * (r * h) * M) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      have e1 : 1 ≤ η * (h * (100 / 99 * M)) := h1.trans (by gcongr; linarith)
      have e2 : η * (h * (100 / 99 * M)) ≤ 1 / 1200 * (h * (100 / 99 * M)) := by gcongr; linarith
      have e3 : 3 * (h * M) ≤ r * (h * M) := by gcongr
      nlinarith
    linarith
  have key := c.cross_acc hG hjd hjm hlK hGl hs ha (α := 98 / 100 * (r * h)) (θ := 99 / 100)
    (slope m _ (by linarith) (by have := (abs_le.mp c.tm).1; linarith))
    (slope _ _ hN (by have := (abs_le.mp c.tN).1; rw [c.N_cast]; linarith)) (by linarith) (by positivity) (by linarith)
    (by norm_num) (big _ (by linarith)) (big _ hN)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
  have f1 : 2.5 * (2 * h / v r) ≤ 8 * (99 / 100) * (98 / 100 * (r * h)) := by
    have e : 2.5 * (2 * h / v r) = 5 * h * (1 / v r) := by ring
    rw [e, v_inv r3]
    have e2 : 5 * h * (r + 1 / (1 - 1 / (r : ℝ))) = 5 * (r * h) + 5 * h * (1 / (1 - 1 / (r : ℝ))) := by ring
    have e3 : 1 / (1 - 1 / (r : ℝ)) ≤ 3 / 2 := by
      have : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have e4 : 5 * h * (1 / (1 - 1 / (r : ℝ))) ≤ 5 * h * (3 / 2) := by gcongr
    have e5 : 3 * h ≤ r * h := by gcongr
    rw [e2]; linarith
  calc 2.5 * (2 * h / v r) * (j - 52 * r / h) ≤ 8 * (99 / 100) * (98 / 100 * (r * h)) * (j - 52 * r / h) := by
        exact mul_le_mul_of_nonneg_right f1 ha'.le
    _ ≤ _ := mul_le_mul_of_nonneg_left haa (by positivity)

end Cut
end Last
