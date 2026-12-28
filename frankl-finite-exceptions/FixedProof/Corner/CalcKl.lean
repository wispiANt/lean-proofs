module

public import FixedProof.Corner.CalcK
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The comparison lemma: a profile on the integers against the lattice at the radius of the same mass. -/
open Finset
namespace Corner

/-- fraction of the top rank -/
noncomputable def frac (F : ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ := (F z - F (k - 1)) / (F k - F (k - 1))

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ}

theorem om_pf_pos (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ} (hz : z ∈ Set.Ioo (A + t + 1) B) : 0 < pf t W Φ z :=
  sum_pos (fun l hl => mul_pos (S.om_pos hz (Nat.le_of_lt (mem_range.1 hl)))
    ((div_pos S.h0 S.C0).trans_le (S.lo _ (S.mem_l hz (Nat.le_of_lt (mem_range.1 hl)))))) ⟨0, by simp⟩

theorem dlatF (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {y : ℝ} (hy : y ∈ Set.Ioo (A + t + 1) B) :
    HasDerivAt (lat t W) (pf t W Φ y * W y) y := by
  have : HasDerivAt (fun y => ∑ l ∈ range (t + 1), W (y - l)) (∑ l ∈ range (t + 1), Φ (y - l) * W (y - l)) y :=
    HasDerivAt.fun_sum fun l hl => shift l (S.dW _ (S.mem_l hy (Nat.le_of_lt (mem_range.1 hl))))
  refine this.congr_deriv ?_
  rw [pf, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  have := (S.pos _ (S.mem_z hy)).ne'
  rw [om]; field_simp

theorem lat_lt (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {x y : ℝ} (hx : x ∈ Set.Ioo (A + t + 1) B) (hy : y ∈ Set.Ioo (A + t + 1) B)
    (hxy : x < y) : lat t W x < lat t W y := by
  have m : ∀ u ∈ Set.Icc x y, u ∈ Set.Ioo (A + t + 1) B := fun u hu => ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc x y) (fun u hu => (S.dlatF (m u hu)).continuousAt.continuousWithinAt)
    (fun u hu => ?_) (Set.left_mem_Icc.2 hxy.le) (Set.right_mem_Icc.2 hxy.le) hxy
  have hu := m u (interior_subset hu)
  rw [(S.dlatF hu).deriv]; exact mul_pos (S.om_pf_pos hu) (S.pos _ (S.mem_z hu))

variable (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {k : ℕ} {z : ℝ} (ka : ((k:ℝ) - 1) ∈ Set.Ioo (A + t + 1) B)
  (kb : (k:ℝ) ∈ Set.Ioo (A + t + 1) B) (hz : z ∈ Set.Icc ((k:ℝ) - 1) k)
include S ka kb hz

theorem frac_mem : 0 ≤ frac (lat t W) k z ∧ frac (lat t W) k z ≤ 1 ∧
    lat t W z = (1 - frac (lat t W) k z) * lat t W (k - 1) + frac (lat t W) k z * lat t W k := by
  have l1 := S.lat_lt ka kb (by linarith)
  have mz : z ∈ Set.Ioo (A + t + 1) B := ⟨ka.1.trans_le hz.1, hz.2.trans_lt kb.2⟩
  have l2 : lat t W (k - 1) ≤ lat t W z := by
    rcases hz.1.eq_or_lt with h | h
    · rw [h]
    · exact (S.lat_lt ka mz h).le
  have l3 : lat t W z ≤ lat t W k := by
    rcases hz.2.eq_or_lt with h | h
    · rw [h]
    · exact (S.lat_lt mz kb h).le
  have p : 0 < lat t W k - lat t W (k - 1) := by linarith
  refine ⟨div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith), ?_⟩
  rw [frac]; field_simp; ring

/-- the chord part -/
theorem chord_part {G G1 : ℝ → ℝ} {c : ℝ} (d1 : ∀ y ∈ Set.Ioo A B, HasDerivAt G (G1 y) y)
    (hM : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, ∃ M', HasDerivAt (fun y => G y + Ng t W Φ G G1 y / pf t W Φ y) M' y ∧ 2 * c * (pf t W Φ y * W y) ≤ M') :
    lat t (fun y => W y * G y) z + c * ((lat t W z - lat t W (k - 1)) * (lat t W k - lat t W z))
      ≤ (1 - frac (lat t W) k z) * lat t (fun y => W y * G y) (k - 1) + frac (lat t W) k z * lat t (fun y => W y * G y) k := by
  have m : ∀ u ∈ Set.Icc ((k:ℝ) - 1) k, u ∈ Set.Ioo (A + t + 1) B := fun u hu => ⟨ka.1.trans_le hu.1, hu.2.trans_lt kb.2⟩
  have l1 := S.lat_lt ka kb (by linarith)
  set F := lat t W with hF
  set Gl := lat t (fun y => W y * G y) with hGl
  set M := fun y => G y + Ng t W Φ G G1 y / pf t W Φ y with hMd
  have dF : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, HasDerivAt F (pf t W Φ y * W y) y := fun y hy => S.dlatF (m y hy)
  have dN : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, ∃ M', HasDerivAt (fun y => M y - 2 * c * F y) M' y ∧ 0 ≤ M' := fun y hy => by
    obtain ⟨M', h1, h2⟩ := hM y hy
    exact ⟨_, h1.fun_sub ((dF y hy).const_mul (2 * c)), by linarith⟩
  have mono : MonotoneOn (fun y => M y - 2 * c * F y) (Set.Icc ((k:ℝ) - 1) k) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨M', h1, -⟩ := dN y hy; exact h1.continuousAt.continuousWithinAt
    · obtain ⟨M', h1, -⟩ := dN y (interior_subset hy); exact h1.differentiableAt.differentiableWithinAt
    · obtain ⟨M', h1, h2⟩ := dN y (interior_subset hy); rw [h1.deriv]; exact h2
  have key := chord_below (F := F) (G := fun y => Gl y - c * F y ^ 2) (M := fun y => M y - 2 * c * F y) hz.1 hz.2 dF
    (fun y hy => (mul_pos (S.om_pf_pos (m y hy)) (S.pos _ (S.mem_z (m y hy)))).le)
    (fun y hy => by
      refine ((S.dGl d1 (m y hy) (S.om_pf_pos (m y hy)).ne').fun_sub (((dF y hy).fun_pow 2).const_mul c)).congr_deriv ?_
      rw [hMd]; push_cast; ring) mono
  have p : 0 < F k - F (k - 1) := by linarith
  have e : (1 - frac F k z) * Gl (k - 1) + frac F k z * Gl k = ((F k - F z) * Gl (k - 1) + (F z - F (k - 1)) * Gl k) / (F k - F (k - 1)) := by
    rw [frac]; field_simp; ring
  rw [e, le_div_iff₀ p]
  have key : (Gl z - c * F z ^ 2) * (F k - F (k - 1)) ≤ (F k - F z) * (Gl (k - 1) - c * F (k - 1) ^ 2) + (F z - F (k - 1)) * (Gl k - c * F k ^ 2) := key
  linarith

/-- the integer part, `g` is only used on the integers -/
theorem int_part {n t' : ℕ} {u g : ℕ → ℝ} (ht : t' ≤ t) (W0 : ∀ j : ℕ, j ≤ n → 0 ≤ W j) (u0 : ∀ j, 0 ≤ u j) (u1 : ∀ j, u j ≤ 1) (hk : t + 1 ≤ k) (hkn : k ≤ n)
    (gu : ∀ j, k ≤ j → j ≤ n → u j ≠ 0 → g k ≤ g j) (gl : ∀ j, k ≤ j + t' → j ≤ k → g j ≤ g k)
    (mass : ∑ j ∈ range (n + 1), W j * u j = lat t W z) :
    (1 - frac (lat t W) k z) * ∑ l ∈ range (t + 1), W ((k:ℝ) - 1 - l) * g (k - 1 - l)
      + frac (lat t W) k z * ∑ l ∈ range (t + 1), W ((k:ℝ) - l) * g (k - l)
      - ∑ j ∈ range (k - t'), W j * |g j - g k| ≤ ∑ j ∈ range (n + 1), W j * u j * g j := by
  obtain ⟨f0, f1, f2⟩ := S.frac_mem ka kb hz
  have c1 : ∀ l ∈ range (t + 1), W ((k - 1 - l : ℕ) : ℝ) = W ((k:ℝ) - 1 - l) := fun l hl => by
    have := mem_range.1 hl
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have c2 : ∀ l ∈ range (t + 1), W ((k - l : ℕ) : ℝ) = W ((k:ℝ) - l) := fun l hl => by
    have := mem_range.1 hl
    rw [Nat.cast_sub (by omega)]
  have := ball_part n k t t' (fun j => W j) u g (frac (lat t W) k z) ht W0 u0 u1 hk hkn f0 f1 gu gl (by
    rw [mass, f2, sum_congr rfl c1, sum_congr rfl c2]; rfl)
  have e1 : ∑ l ∈ range (t + 1), W ((k - 1 - l : ℕ) : ℝ) * g (k - 1 - l) = ∑ l ∈ range (t + 1), W ((k:ℝ) - 1 - l) * g (k - 1 - l) :=
    sum_congr rfl fun l hl => by rw [c1 l hl]
  have e2 : ∑ l ∈ range (t + 1), W ((k - l : ℕ) : ℝ) * g (k - l) = ∑ l ∈ range (t + 1), W ((k:ℝ) - l) * g (k - l) :=
    sum_congr rfl fun l hl => by rw [c2 l hl]
  rw [e1, e2] at this
  exact this

/-- both parts for one monotone function -/
theorem core {n t' : ℕ} {u : ℕ → ℝ} {G G1 : ℝ → ℝ} {c : ℝ} (ht : t' ≤ t) (d1 : ∀ y ∈ Set.Ioo A B, HasDerivAt G (G1 y) y)
    (G0 : ∀ y ∈ Set.Ioo A B, k - t' ≤ y → 0 ≤ G1 y)
    (hM : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, ∃ M', HasDerivAt (fun y => G y + Ng t W Φ G G1 y / pf t W Φ y) M' y ∧ 2 * c * (pf t W Φ y * W y) ≤ M')
    (W0 : ∀ j : ℕ, j ≤ n → 0 ≤ W j) (u0 : ∀ j, 0 ≤ u j) (u1 : ∀ j, u j ≤ 1) (hk : t + 1 ≤ k) (hkn : k ≤ n) (top : ∀ j : ℕ, u j ≠ 0 → (j:ℝ) < B)
    (mass : ∑ j ∈ range (n + 1), W j * u j = lat t W z) :
    lat t (fun y => W y * G y) z + c * ((lat t W z - lat t W (k - 1)) * (lat t W k - lat t W z)) - ∑ j ∈ range (k - t'), W j * |G j - G k|
      ≤ ∑ j ∈ range (n + 1), W j * u j * G j := by
  have a := S.chord_part ka kb hz d1 hM
  have mk := S.mem_z kb
  have mono : ∀ x y : ℝ, k - t' ≤ x → x ∈ Set.Ioo A B → y ∈ Set.Ioo A B → x ≤ y → G x ≤ G y := fun x y hx' hx hy hxy => by
    have m : ∀ u ∈ Set.Icc x y, u ∈ Set.Ioo A B := fun u hu => ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩
    exact monotoneOn_of_deriv_nonneg (convex_Icc x y) (fun u hu => (d1 u (m u hu)).continuousAt.continuousWithinAt)
      (fun u hu => (d1 u (m u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(d1 u (m u (interior_subset hu))).deriv]; exact G0 u (m u (interior_subset hu)) (hx'.trans (interior_subset hu).1))
      (Set.left_mem_Icc.2 hxy) (Set.right_mem_Icc.2 hxy) hxy
  have b := S.int_part ka kb hz (g := fun j => G j) ht W0 u0 u1 hk hkn (fun j h1 h2 h3 => mono _ _ (by linarith [Nat.cast_nonneg (α := ℝ) t']) mk ⟨mk.1.trans_le (by exact_mod_cast h1), top j h3⟩ (by exact_mod_cast h1))
    (fun j h1 h2 => mono _ _ (by have : (k:ℝ) ≤ j + t' := by exact_mod_cast h1
                                 linarith) ⟨by have : (k:ℝ) ≤ j + t' := by exact_mod_cast h1
                                               have : (t':ℝ) ≤ t := by exact_mod_cast ht
                                               linarith [ka.1], lt_of_le_of_lt (by exact_mod_cast h2) mk.2⟩ mk (by exact_mod_cast h2)) mass
  have c1 : ∑ l ∈ range (t + 1), W ((k:ℝ) - 1 - l) * G ((k - 1 - l : ℕ) : ℝ) = lat t (fun y => W y * G y) (k - 1) := sum_congr rfl fun l hl => by
    have := mem_range.1 hl
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have c2 : ∑ l ∈ range (t + 1), W ((k:ℝ) - l) * G ((k - l : ℕ) : ℝ) = lat t (fun y => W y * G y) k := sum_congr rfl fun l hl => by
    have := mem_range.1 hl
    rw [Nat.cast_sub (by omega)]
  rw [c1, c2] at b
  linarith
end Sys

/-- `|U[g] - Λ_z[g]| ≤ K δ Q + tail` and `Q ≥ c (F z - F (k-1)) (F k - F z) / W - tail` -/
theorem compare (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → K * er h w ≤ 1 → ∀ (k n t' : ℕ) (z : ℝ) (u : ℕ → ℝ), t' ≤ t → ((k:ℝ) - 1) ∈ Set.Ioo (A + t + 1) B →
    (k:ℝ) ∈ Set.Ioo (A + t + 1) B → z ∈ Set.Icc ((k:ℝ) - 1) k → (∀ j : ℕ, j ≤ n → 0 ≤ W j) → (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) →
    t + 1 ≤ k → k ≤ n → (∀ j : ℕ, u j ≠ 0 → (j:ℝ) < B) → ∑ j ∈ range (n + 1), W j * u j = lat t W z →
    (∀ (g g1 g2 : ℝ → ℝ) (δ₀ ρ δ₂ δ : ℝ), 0 ≤ δ₀ → 0 ≤ ρ → 0 ≤ δ₂ → δ₀ + ρ / h ≤ δ → δ₂ ≤ δ * h → (∀ y ∈ Set.Ioo A B, HasDerivAt g (g1 y) y) → (∀ y ∈ Set.Ioo A B, HasDerivAt g1 (g2 y) y) →
      (∀ y ∈ Set.Ioo A B, y ≤ k → |g1 y| ≤ δ₀ + ρ * (k - y)) → (∀ y ∈ Set.Ioo A B, k - t' ≤ y → |g1 y| ≤ δ) →
      (∀ y ∈ Set.Ioo A B, y ≤ k → |g2 y| ≤ δ₂) →
      |∑ j ∈ range (n + 1), W j * u j * g j - lat t (fun y => W y * g y) z|
        ≤ K * δ * (∑ j ∈ range (n + 1), W j * u j * j - lat t (fun y => W y * y) z) + ∑ j ∈ range (k - t'), W j * (K * δ * |(j:ℝ) - k| + |g j - g k|)) ∧
    ((z - (k - 1)) * (k - z) * W k / 100 ≤ ∑ j ∈ range (n + 1), W j * u j * j - lat t (fun y => W y * y) z + ∑ j ∈ range (k - t'), W j * |(j:ℝ) - k|) ∧
    lat t (fun y => W y * y) z ≤ (1 - frac (lat t W) k z) * lat t (fun y => W y * y) (k - 1) + frac (lat t W) k z * lat t (fun y => W y * y) k ∧
    1 - frac (lat t W) k z ≤ 6 * (k - z) := by
  obtain ⟨K, hK, H⟩ := Sys.Mder C hC
  have K0 : 0 < K := by linarith
  have C0 : 0 < C := by linarith
  refine ⟨4 * K + 4 + 4 * C, by linarith, fun h w t A B W Φ Φ1 Φ2 Φ3 S hs k n t' z u ht ka kb hz W0 u0 u1 hk hkn top mass => ?_⟩
  have h0 := S.h0; have w0 := S.w0
  have er0 : 0 < er h w := by rw [er]; positivity
  have hle : h ≤ er h w := by rw [er]; have : 0 < 1 / (w * h ^ 2) := by positivity
                              linarith
  have k1 : 4 * K * er h w ≤ 1 := by nlinarith
  have k2 : 4 * C * er h w ≤ 1 := by nlinarith
  have k3 : K * er h w ≤ 1 := by nlinarith
  have m : ∀ u ∈ Set.Icc ((k:ℝ) - 1) k, u ∈ Set.Ioo (A + t + 1) B := fun u hu => ⟨ka.1.trans_le hu.1, hu.2.trans_lt kb.2⟩
  have dx : ∀ y ∈ Set.Ioo A B, HasDerivAt (fun y : ℝ => y) ((fun _ => 1 : ℝ → ℝ) y) y := fun y _ => hasDerivAt_id y
  have dx2 : ∀ y ∈ Set.Ioo A B, HasDerivAt (fun _ => 1 : ℝ → ℝ) ((fun _ => 0 : ℝ → ℝ) y) y := fun y _ => hasDerivAt_const y 1
  have Hx := fun y hy => H h w t A B W Φ Φ1 Φ2 Φ3 S k3 (fun y => y) (fun _ => 1) (fun _ => 0) 1 0 0 k zero_le_one le_rfl le_rfl dx dx2
    (fun y _ _ => by simp) (fun y _ _ => by simp) y (m y hy) hy.2 (by linarith [hy.1])
  have Wk := S.pos _ (S.mem_z kb)
  have Wmono : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, W y ≤ W k ∧ W k / 2 ≤ W y := fun y hy => by
    have my := S.mem_z (m y hy); have mk := S.mem_z kb
    have a := S.log_lo my mk hy.2
    have b := S.mvt (fun u hu => S.dlog hu) my mk (K := C * h) (fun u hu => by
      have hu' : u ∈ Set.Ioo A B := ⟨my.1.trans_le hu.1, hu.2.trans_lt mk.2⟩
      have l := S.lo u hu'; have : 0 < h / C := by positivity
      rw [abs_of_pos (by linarith)]; exact S.hi u hu') hy.2
    have a0 : 0 ≤ h / C * (k - y) := mul_nonneg (by positivity) (by linarith [hy.2])
    constructor
    · exact (Real.log_le_log_iff (S.pos _ my) Wk).1 (by linarith)
    · have b := (abs_le.1 b).2
      have : C * h * (k - y) ≤ 1 / 4 := by
        calc _ ≤ C * h * 1 := by gcongr; linarith [hy.1]
          _ ≤ C * er h w := by rw [mul_one]; gcongr
          _ ≤ _ := by linarith
      have l2 : (1:ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [← Real.log_le_log_iff (by positivity) (S.pos _ my), Real.log_div Wk.ne' two_ne_zero]
      linarith
  have fl : ∀ x y : ℝ, x ∈ Set.Icc ((k:ℝ) - 1) k → y ∈ Set.Icc ((k:ℝ) - 1) k → x ≤ y → W k / 4 * (y - x) ≤ lat t W y - lat t W x := fun x y hx hy hxy => by
    have sub : ∀ u ∈ Set.Icc x y, u ∈ Set.Icc ((k:ℝ) - 1) k := fun u hu => ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    refine (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv (fun u hu => (S.dlatF (m u (sub u hu))).continuousAt.continuousWithinAt)
      (fun u hu => (S.dlatF (m u (sub u (interior_subset hu)))).differentiableAt.differentiableWithinAt) (fun u hu => ?_) x
      (Set.left_mem_Icc.2 hxy) y (Set.right_mem_Icc.2 hxy) hxy
    have hu := sub u (interior_subset hu)
    rw [(S.dlatF (m u hu)).deriv]
    have a := (Hx u hu).1; have b := (Wmono u hu).2
    calc W k / 4 = 1 / 2 * (W k / 2) := by ring
      _ ≤ _ := by gcongr
  have fu : lat t W k - lat t W z ≤ 3 / 2 * W k * (k - z) := by
    have sub : ∀ u ∈ Set.Icc z k, u ∈ Set.Icc ((k:ℝ) - 1) k := fun u hu => ⟨hz.1.trans hu.1, hu.2⟩
    refine (convex_Icc z k).image_sub_le_mul_sub_of_deriv_le (fun u hu => (S.dlatF (m u (sub u hu))).continuousAt.continuousWithinAt)
      (fun u hu => (S.dlatF (m u (sub u (interior_subset hu)))).differentiableAt.differentiableWithinAt) (fun u hu => ?_) z
      (Set.left_mem_Icc.2 hz.2) k (Set.right_mem_Icc.2 hz.2) hz.2
    have hu := sub u (interior_subset hu)
    rw [(S.dlatF (m u hu)).deriv]
    have a := (Hx u hu).2.1; have b := (Wmono u hu).1
    have := S.pos _ (S.mem_z (m u hu))
    gcongr
  refine ⟨fun g g1 g2 δ₀ ρ δ₂ δ δ00 ρ0 δ20 hδ hδ2 d1 d2 b1 b1' b2 => ?_, ?_, ?_, ?_⟩
  · set K' := 4 * K + 4 + 4 * C with hK'
    have ρh : 0 ≤ ρ / h := by positivity
    have δ0 : 0 ≤ δ := by linarith
    have both : ∀ σ : ℝ, |σ| = 1 → σ * (∑ j ∈ range (n + 1), W j * u j * g j - lat t (fun y => W y * g y) z)
        ≥ -(K' * δ * (∑ j ∈ range (n + 1), W j * u j * j - lat t (fun y => W y * y) z) + ∑ j ∈ range (k - t'), W j * (K' * δ * |(j:ℝ) - k| + |g j - g k|)) := by
      intro σ hσ
      have sg : ∀ y, |σ * g1 y| = |g1 y| := fun y => by rw [abs_mul, hσ, one_mul]
      have D1 : ∀ y ∈ Set.Ioo A B, HasDerivAt (fun y => K' * δ * y + σ * g y) ((fun y => K' * δ + σ * g1 y) y) y := fun y hy =>
        (((hasDerivAt_id y).const_mul (K' * δ)).fun_add ((d1 y hy).const_mul σ)).congr_deriv (by simp)
      have D2 : ∀ y ∈ Set.Ioo A B, HasDerivAt (fun y => K' * δ + σ * g1 y) ((fun y => σ * g2 y) y) y := fun y hy =>
        ((d2 y hy).const_mul σ).const_add _
      have Kd : 0 ≤ K' * δ := by positivity
      have := S.core ka kb hz (u := u) (c := 0) ht D1 (fun y hy hy' => by
          have := (abs_le.1 ((sg y).le.trans (b1' y hy hy'))).1
          have : δ ≤ K' * δ := le_mul_of_one_le_left δ0 (by rw [hK']; linarith)
          show 0 ≤ K' * δ + σ * g1 y; linarith)
        (fun y hy => by
          obtain ⟨-, -, M', h1, h2⟩ := H h w t A B W Φ Φ1 Φ2 Φ3 S k3 (fun y => K' * δ * y + σ * g y) (fun y => K' * δ + σ * g1 y) (fun y => σ * g2 y)
            (K' * δ + δ₀) ρ δ₂ k (by positivity) ρ0 δ20 D1 D2 (fun y hy hy' => by
              refine (abs_add_le _ _).trans ?_
              rw [abs_of_nonneg Kd, sg]; linarith [b1 y hy hy'])
            (fun y hy hy' => by rw [abs_mul, hσ, one_mul]; exact b2 y hy hy') y (m y hy) hy.2 (by linarith [hy.1])
          refine ⟨M', h1, ?_⟩
          have h2 := (abs_le.1 h2).1
          have h3 := (abs_le.1 ((sg y).le.trans (b1 y (S.mem_z (m y hy)) hy.2))).1
          have hky : ρ * (k - y) ≤ ρ / h := by
            rw [div_eq_mul_one_div]; gcongr
            rw [le_div_iff₀ h0]
            have a1 : (k - y) * h ≤ 1 * h := by gcongr; linarith [hy.1]
            linarith [S.h1]
          have h3 : -δ ≤ σ * g1 y := by linarith
          have e : δ₂ / h ≤ δ := by rw [div_le_iff₀ h0]; exact hδ2
          have : K * ((K' * δ + δ₀ + ρ / h) * er h w + δ₂ / h) ≤ 1 / 4 * (K' * δ + δ) + K * δ := by
            calc _ = (K * er h w) * (K' * δ + (δ₀ + ρ / h)) + K * (δ₂ / h) := by ring
              _ ≤ 1 / 4 * (K' * δ + δ) + K * δ := by gcongr; linarith
          have e2 : K' * δ = 4 * K * δ + 4 * δ + 4 * C * δ := by rw [hK']; ring
          have : 0 ≤ C * δ := by positivity
          have : 0 ≤ K * δ := by positivity
          rw [mul_zero, zero_mul]
          linarith) W0 u0 u1 hk hkn top mass
      have e1 : ∑ j ∈ range (n + 1), W j * u j * (K' * δ * j + σ * g j) = K' * δ * ∑ j ∈ range (n + 1), W j * u j * j + σ * ∑ j ∈ range (n + 1), W j * u j * g j := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      have e2 : lat t (fun y => W y * (K' * δ * y + σ * g y)) z = K' * δ * lat t (fun y => W y * y) z + σ * lat t (fun y => W y * g y) z := by
        rw [lat, lat, lat, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      have e3 : ∑ j ∈ range (k - t'), W j * |(K' * δ * (j:ℝ) + σ * g j) - (K' * δ * k + σ * g k)| ≤ ∑ j ∈ range (k - t'), W j * (K' * δ * |(j:ℝ) - k| + |g j - g k|) := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (W0 j (by have := mem_range.1 hj; omega))
        have : (K' * δ * (j:ℝ) + σ * g j) - (K' * δ * k + σ * g k) = K' * δ * ((j:ℝ) - k) + σ * (g j - g k) := by ring
        rw [this]; refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul (K' * δ), abs_mul σ, hσ, one_mul, abs_of_nonneg Kd]
      rw [e1, e2, zero_mul] at this
      linarith
    have p1 := both 1 abs_one
    have p2 := both (-1) (by simp)
    rw [abs_le]; constructor <;> linarith
  · -- quadratic lower bound
    set c := 1 / (6 * W k) with hc
    have c0 : 0 < c := by positivity
    have := S.core ka kb hz (u := u) (c := c) ht dx (fun y _ _ => zero_le_one) (fun y hy => by
        obtain ⟨-, p2, M', h1, h2⟩ := Hx y hy
        refine ⟨M', h1, ?_⟩
        have h2 := (abs_le.1 h2).1
        have : K * ((1 + 0 / h) * er h w + 0 / h) ≤ 1 / 4 := by rw [zero_div, add_zero, add_zero, one_mul]; linarith
        have w1 := (Wmono y hy).1
        have wy := S.pos _ (S.mem_z (m y hy))
        have : 2 * c * (pf t W Φ y * W y) ≤ 1 / 2 := by
          calc _ ≤ 2 * c * (3 / 2 * W k) := by gcongr
            _ = _ := by rw [hc]; field_simp; norm_num
        linarith) W0 u0 u1 hk hkn top mass
    have q1 := fl (k - 1) z ⟨le_rfl, by linarith⟩ hz hz.1
    have q2 := fl z k hz ⟨by linarith, le_rfl⟩ hz.2
    have z1 : 0 ≤ z - (k - 1) := by linarith [hz.1]
    have z2 : 0 ≤ k - z := by linarith [hz.2]
    have q3 : (z - (k - 1)) * (k - z) * W k / 100 ≤ c * ((lat t W z - lat t W (k - 1)) * (lat t W k - lat t W z)) := by
      calc _ ≤ (z - (k - 1)) * (k - z) * W k / 96 := by
            have : 0 ≤ (z - (k - 1)) * (k - z) * W k := by positivity
            linarith
        _ = c * ((W k / 4 * (z - (k - 1))) * (W k / 4 * (k - z))) := by rw [hc]; field_simp; ring
        _ ≤ _ := by
          have b1 : 0 ≤ W k / 4 * (z - (k - 1)) := by positivity
          have b2 : 0 ≤ W k / 4 * (k - z) := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul q1 q2 b2 (b1.trans q1)) c0.le
    linarith
  · have := S.chord_part ka kb hz (c := 0) dx (fun y hy => by
      obtain ⟨-, p2, M', h1, h2⟩ := Hx y hy
      refine ⟨M', h1, ?_⟩
      have h2 := (abs_le.1 h2).1
      have : K * ((1 + 0 / h) * er h w + 0 / h) ≤ 1 / 4 := by rw [zero_div, add_zero, add_zero, one_mul]; linarith
      rw [mul_zero, zero_mul]; linarith)
    rw [zero_mul, add_zero] at this
    exact this
  · have q1 := fl (k - 1) k ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have p : 0 < lat t W k - lat t W (k - 1) := by linarith
    have e : 1 - frac (lat t W) k z = (lat t W k - lat t W z) / (lat t W k - lat t W (k - 1)) := by rw [frac]; field_simp; ring
    rw [e, div_le_iff₀ p]
    have z2 : 0 ≤ (k:ℝ) - z := by linarith [hz.2]
    have := mul_le_mul_of_nonneg_left q1 (by linarith : 0 ≤ 6 * ((k:ℝ) - z))
    linarith
end Corner
