module

public import FixedProof.Corner.CalcKl
public import FixedProof.Corner.CalcLat

@[expose] public section

/-! Profiles in the window: the comparison lemma with all side conditions discharged. -/
open Finset
namespace Corner

theorem Sys.sub {C h w : ℝ} {t : ℕ} {A B A' B' : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) (hA : A ≤ A') (hB : B' ≤ B) :
    Sys C h w t A' B' W Φ Φ1 Φ2 Φ3 := by
  have m : ∀ y ∈ Set.Ioo A' B', y ∈ Set.Ioo A B := fun y hy => ⟨hA.trans_lt hy.1, hy.2.trans_le hB⟩
  exact ⟨S.C1, S.h0, S.h1, S.w1, S.wh, fun y hy => S.pos _ (m y hy), fun y hy => S.dW _ (m y hy), fun y hy => S.d1 _ (m y hy),
    fun y hy => S.d2 _ (m y hy), fun y hy => S.d3 _ (m y hy), fun y hy => S.lo _ (m y hy), fun y hy => S.hi _ (m y hy),
    fun y hy => S.neg _ (m y hy), fun y hy => S.b1 _ (m y hy), fun y hy => S.b2 _ (m y hy), fun y hy => S.b3 _ (m y hy), S.tail⟩

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {k : ℕ} {z : ℝ}
  (ka : ((k:ℝ) - 1) ∈ Set.Ioo (A + t + 1) B) (kb : (k:ℝ) ∈ Set.Ioo (A + t + 1) B) (hz : z ∈ Set.Icc ((k:ℝ) - 1) k)
include S ka kb hz

/-- the integer part for `j + 1_{j = k₀}` -/
theorem ind_part {n t' k₀ : ℕ} {u : ℕ → ℝ} (ht : t' ≤ t) (W0 : ∀ j : ℕ, j ≤ n → 0 ≤ W j) (u0 : ∀ j, 0 ≤ u j) (u1 : ∀ j, u j ≤ 1) (hk : t + 1 ≤ k)
    (hkn : k ≤ n) (mass : ∑ j ∈ range (n + 1), W j * u j = lat t W z) (h0 : k₀ ≤ k) :
    (1 - frac (lat t W) k z) * (lat t (fun y => W y * y) (k - 1) + ∑ l ∈ range (t + 1), W ((k:ℝ) - 1 - l) * (if k - 1 - l = k₀ then 1 else 0))
      + frac (lat t W) k z * (lat t (fun y => W y * y) k + ∑ l ∈ range (t + 1), W ((k:ℝ) - l) * (if k - l = k₀ then 1 else 0))
      - ∑ j ∈ range (k - t'), W j * (|(j:ℝ) - k| + 1) ≤ ∑ j ∈ range (n + 1), W j * u j * j + W k₀ * u k₀ := by
  have mono : ∀ i j : ℕ, i ≤ j → (i:ℝ) + (if i = k₀ then 1 else 0) ≤ j + (if j = k₀ then 1 else 0) := fun i j hij => by
    split_ifs with h1 h2 h2
    · exact_mod_cast (by omega : i + 1 ≤ j + 1)
    · exact_mod_cast (by omega : i + 1 ≤ j + 0)
    · exact_mod_cast (by omega : i + 0 ≤ j + 1)
    · exact_mod_cast (by omega : i + 0 ≤ j + 0)
  have := S.int_part ka kb hz (g := fun j => (j:ℝ) + if j = k₀ then 1 else 0) ht W0 u0 u1 hk hkn (fun j h1 _ _ => mono k j h1) (fun j _ h2 => mono j k h2) mass
  have e1 : ∑ l ∈ range (t + 1), W ((k:ℝ) - 1 - l) * (((k - 1 - l : ℕ) : ℝ) + if k - 1 - l = k₀ then 1 else 0)
      = lat t (fun y => W y * y) (k - 1) + ∑ l ∈ range (t + 1), W ((k:ℝ) - 1 - l) * (if k - 1 - l = k₀ then 1 else 0) := by
    rw [lat, ← sum_add_distrib]; refine sum_congr rfl fun l hl => ?_
    have := mem_range.1 hl
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), mul_add]; simp
  have e2 : ∑ l ∈ range (t + 1), W ((k:ℝ) - l) * (((k - l : ℕ) : ℝ) + if k - l = k₀ then 1 else 0)
      = lat t (fun y => W y * y) k + ∑ l ∈ range (t + 1), W ((k:ℝ) - l) * (if k - l = k₀ then 1 else 0) := by
    rw [lat, ← sum_add_distrib]; refine sum_congr rfl fun l hl => ?_
    have := mem_range.1 hl
    rw [Nat.cast_sub (by omega), mul_add]
  have e3 : ∑ j ∈ range (n + 1), W j * u j * ((j:ℝ) + if j = k₀ then 1 else 0) = ∑ j ∈ range (n + 1), W j * u j * j + W k₀ * u k₀ := by
    simp only [mul_add, sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro j _ hj; rw [if_neg hj, mul_zero]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  have e4 : ∑ j ∈ range (k - t'), W j * |((j:ℝ) + if j = k₀ then 1 else 0) - (k + if k = k₀ then 1 else 0)| ≤ ∑ j ∈ range (k - t'), W j * (|(j:ℝ) - k| + 1) := by
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (W0 j (by have := mem_range.1 hj; omega))
    have e : ((j:ℝ) + if j = k₀ then 1 else 0) - (k + if k = k₀ then 1 else 0) = ((j:ℝ) - k) + ((if j = k₀ then 1 else 0) - (if k = k₀ then 1 else 0)) := by ring
    rw [e]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    split_ifs <;> norm_num
  rw [e1, e2, e3] at this
  linarith
end Sys

theorem gb_neg_one (N : ℕ) : gb N (-1) = 0 := by simp [gb]

/-- `Σ W u j - Λ_z[id]` -/
noncomputable def Dat.Qu {r : ℕ} (P : Dat r) (s : ℕ) (D : ℝ) (u : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ range (s + 1), P.W s D j * u j * j - lat P.t (fun y => P.W s D y * y) z
/-- length of the visible part of the lattice -/
noncomputable def Dat.tt {r : ℕ} (P : Dat r) : ℕ := ⌈P.et * P.t⌉₊ + 1
/-- a negligible mass -/
noncomputable def Dat.ta {r : ℕ} (P : Dat r) (s : ℕ) (D z : ℝ) : ℝ := (P.w ^ 98)⁻¹ * P.W s D z

structure Pro {r : ℕ} (K K₂ : ℝ) (P : Dat r) (s : ℕ) (D : ℝ) (u : ℕ → ℝ) (z : ℝ) : Prop where
  wf : WF K P s D
  lo : 2 * P.w * Real.exp (-(P.h / K * (P.et * P.t))) ≤ (P.w ^ 98)⁻¹
  ke : K₂ * (K * P.et) ≤ 1
  hz : |z - P.x s| ≤ 3 * P.et * P.t
  u0 : ∀ j, 0 ≤ u j
  u1 : ∀ j, u j ≤ 1
  top : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → u j = 0
  mass : ∑ j ∈ range (s + 1), P.W s D j * u j = P.F s D z

namespace WF
variable {r : ℕ} {K : ℝ} {P : Dat r} {s : ℕ} {D z : ℝ} (wf : WF K P s D)
include wf

theorem t6 : 6 * P.et * P.t < 2 * P.t - 1 := by
  have := (wf.mem (P.x s - 6 * P.et * P.t) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith [wf.et0])])).1
  linarith

theorem zt (hz : |z - P.x s| ≤ 6 * P.et * P.t) : (P.t : ℝ) < z := by
  obtain ⟨⟨h, -⟩, -⟩ := wf.wide _ (wf.S.mem_l (wf.mem z hz) (le_refl (P.t + 1)))
  push_cast at h; linarith

/-- the top rank `k = ⌈z⌉` -/
theorem kk (hz : |z - P.x s| ≤ 3 * P.et * P.t) : z ∈ Set.Icc ((⌈z⌉₊:ℝ) - 1) ⌈z⌉₊ ∧ P.t + 1 ≤ ⌈z⌉₊ ∧ ⌈z⌉₊ ≤ s ∧ P.tt ≤ P.t ∧
    |(⌈z⌉₊:ℝ) - P.x s| ≤ 4 * P.et * P.t ∧ (P.tt:ℝ) ≤ P.et * P.t + 2 ∧ P.et * P.t + 1 ≤ P.tt := by
  have eb := wf.eb; have t6 := wf.t6
  have z0 := wf.zt (hz.trans (by linarith [wf.et0]))
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have a := Nat.le_ceil z; have b := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
  have c := Nat.le_ceil (P.et * P.t); have d := Nat.ceil_lt_add_one (wf.et0.le)
  have hz' := abs_le.1 hz
  have e : (P.tt:ℝ) = ⌈P.et * P.t⌉₊ + 1 := by rw [Dat.tt]; push_cast; ring
  refine ⟨⟨by linarith, a⟩, ?_, ?_, ?_, by rw [abs_le]; constructor <;> linarith, by rw [e]; linarith, by rw [e]; linarith⟩
  · have : (P.t:ℝ) < ⌈z⌉₊ := by linarith
    exact_mod_cast this
  · -- `z ≤ s / 2`
    have sm := wf.sm
    have va := (abs_le.1 (wf.va z (hz.trans (by linarith [wf.et0]))).1).2
    have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
    have m0 : (0:ℝ) < s := by linarith [wf.m2, sm.w0]
    have kk : K * (P.et * P.h) ≤ P.h := by
      calc _ = K * P.et * P.h := by ring
        _ ≤ 1 * P.h := by have := sm.h0; gcongr; exact sm.Ke
        _ = _ := one_mul _
    have : z / s ≤ 1 / 2 := by linarith
    rw [div_le_iff₀ m0] at this
    have : (⌈z⌉₊:ℝ) ≤ s := by linarith
    exact_mod_cast this
  · have : (P.tt:ℝ) ≤ P.t := by rw [e]; linarith
    exact_mod_cast this

theorem Wpos {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ P.x s + 6 * P.et * P.t) : 0 < P.W s D y :=
  (wf.decay h0 h (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith [wf.et0])])).1

theorem low (lo : 2 * P.w * Real.exp (-(P.h / K * (P.et * P.t))) ≤ (P.w ^ 98)⁻¹) (hz : |z - P.x s| ≤ 3 * P.et * P.t) :
    ∑ j ∈ range (⌈z⌉₊ - P.tt), P.W s D j ≤ P.ta s D z := by
  obtain ⟨a, b, c, d, e, f, g⟩ := wf.kk hz
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have K0 : 0 < K := by linarith [sm.K0]
  have hz6 : |z - P.x s| ≤ 6 * P.et * P.t := hz.trans (by linarith [wf.et0])
  have W0 := wf.S.pos _ (wf.S.mem_z (wf.mem z hz6))
  have key : ∀ j ∈ range (⌈z⌉₊ - P.tt), P.W s D j ≤ P.W s D z * Real.exp (-(P.h / K * (P.et * P.t))) := fun j hj => by
    have hj := mem_range.1 hj
    have hj' : (j:ℝ) + P.tt + 1 ≤ ⌈z⌉₊ := by exact_mod_cast (by omega : j + P.tt + 1 ≤ ⌈z⌉₊)
    refine (wf.decay (Nat.cast_nonneg j) (by linarith [a.1]) hz6).2.trans ?_
    gcongr; linarith [a.1]
  refine (sum_le_card_nsmul _ _ _ key).trans ?_
  rw [nsmul_eq_mul, card_range, Dat.ta]
  have : ((⌈z⌉₊ - P.tt : ℕ) : ℝ) ≤ 2 * P.w := le_trans (by exact_mod_cast (by omega : ⌈z⌉₊ - P.tt ≤ s)) wf.m3
  calc _ ≤ 2 * P.w * (P.W s D z * Real.exp (-(P.h / K * (P.et * P.t)))) := by gcongr
    _ = 2 * P.w * Real.exp (-(P.h / K * (P.et * P.t))) * P.W s D z := by ring
    _ ≤ _ := by gcongr
end WF

theorem Pro.zero {r : ℕ} {K K₂ : ℝ} {P : Dat r} {s : ℕ} {D z : ℝ} {u : ℕ → ℝ} (H : Pro K K₂ P s D u z) (f : ℕ → ℝ) :
    ∑ j ∈ range (s + 1), P.W s D j * u j * f j = ∑ j ∈ range (min s ⌊P.x s + 3 * P.et * P.t + 1⌋₊ + 1), P.W s D j * u j * f j := by
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun j h1 h2 => ?_
  have h1 := mem_range.1 h1
  have h2 : ⌊P.x s + 3 * P.et * P.t + 1⌋₊ < j := by have : ¬ j < _ := fun h => h2 (mem_range.2 h); omega
  have := (Nat.floor_lt' (by omega)).1 h2
  rw [H.top j (by linarith [H.wf.et0]), mul_zero, zero_mul]

set_option maxHeartbeats 800000 in
theorem pro_cmp (K : ℝ) (hK : 1 ≤ K) : ∃ K₂ : ℝ, 1 ≤ K₂ ∧ ∀ (r : ℕ) (P : Dat r) (s : ℕ) (D : ℝ) (u : ℕ → ℝ) (z : ℝ), Pro K K₂ P s D u z →
    (∀ (g g1 g2 : ℝ → ℝ) (δ₀ ρ δ₂ δ θ : ℝ), 0 ≤ δ₀ → 0 ≤ ρ → 0 ≤ δ₂ → δ₀ + ρ / P.h ≤ δ → δ₂ ≤ δ * P.h →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), HasDerivAt g (g1 y) y) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), HasDerivAt g1 (g2 y) y) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), y ≤ ⌈z⌉₊ → |g1 y| ≤ δ₀ + ρ * (⌈z⌉₊ - y)) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), P.x s - 6 * P.et * P.t ≤ y → |g1 y| ≤ δ) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), y ≤ ⌈z⌉₊ → |g2 y| ≤ δ₂) →
      ∑ j ∈ range (⌈z⌉₊ - P.tt), P.W s D j * |g j - g ⌈z⌉₊| ≤ θ →
      |∑ j ∈ range (s + 1), P.W s D j * u j * g j - lat P.t (fun y => P.W s D y * g y) z| ≤ K₂ * δ * (P.Qu s D u z + 2 * P.w * P.ta s D z) + θ) ∧
    (z - (⌈z⌉₊ - 1)) * (⌈z⌉₊ - z) * P.W s D ⌈z⌉₊ / 100 ≤ P.Qu s D u z + 2 * P.w * P.ta s D z ∧
    P.W s D (⌈z⌉₊ - 1 : ℕ) * (1 - u (⌈z⌉₊ - 1)) ≤ P.Qu s D u z + 4 * P.w * P.ta s D z ∧
    P.W s D ⌈z⌉₊ * (1 - u ⌈z⌉₊) ≤ P.Qu s D u z + 4 * P.w * P.ta s D z + 6 * (⌈z⌉₊ - z) * P.W s D ⌈z⌉₊ := by
  obtain ⟨K₂, h2, HC⟩ := compare K hK
  refine ⟨K₂, h2, fun r P s D u z H => ?_⟩
  have wf := H.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0
  have et0 := wf.et0; have eb := wf.eb; have t6 := wf.t6
  obtain ⟨a, b, c, d, e, f, g⟩ := wf.kk H.hz
  have low := wf.low H.lo H.hz
  set k := ⌈z⌉₊ with hk
  have e' := abs_le.1 e
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have hB := (wf.mem (P.x s + 6 * P.et * P.t) (by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)])).2
  have S := wf.S.sub (A' := P.x s - 3 * P.t + 2) (B' := P.x s + 5 * P.et * P.t) (by linarith) (by linarith)
  set n := min s ⌊P.x s + 3 * P.et * P.t + 1⌋₊ with hn
  have kn : k ≤ n := le_min c (Nat.le_floor (by have := (abs_le.1 H.hz).2; linarith [a.1]))
  have x0 : 0 ≤ P.x s + 3 * P.et * P.t + 1 := by have : (0:ℝ) ≤ k := Nat.cast_nonneg k
                                                 linarith [(abs_le.1 H.hz).2, a.1]
  have nn : ∀ j : ℕ, j ≤ n → (j:ℝ) ≤ P.x s + 3 * P.et * P.t + 1 := fun j hj => by
    have : (j:ℝ) ≤ ⌊P.x s + 3 * P.et * P.t + 1⌋₊ := by exact_mod_cast hj.trans (min_le_right _ _)
    exact this.trans (Nat.floor_le x0)
  have W0 : ∀ j : ℕ, j ≤ n → 0 ≤ P.W s D j := fun j hj => (wf.Wpos (Nat.cast_nonneg j) ((nn j hj).trans (by linarith))).le
  have mass : ∑ j ∈ range (n + 1), P.W s D j * u j = lat P.t (P.W s D) z := by
    have := H.zero (fun _ => 1)
    simp only [mul_one] at this
    rw [← this]; exact H.mass
  have ka : ((k:ℝ) - 1) ∈ Set.Ioo (P.x s - 3 * P.t + 2 + P.t + 1) (P.x s + 5 * P.et * P.t) := ⟨by linarith, by linarith⟩
  have kb : (k:ℝ) ∈ Set.Ioo (P.x s - 3 * P.t + 2 + P.t + 1) (P.x s + 5 * P.et * P.t) := ⟨by linarith, by linarith⟩
  have her : K₂ * er P.h P.w ≤ 1 := le_trans (by gcongr; exact wf.er1) H.ke
  obtain ⟨c1, c2, c3, c4⟩ := HC _ _ _ _ _ _ _ _ _ _ S her k n P.tt z u d ka kb a W0 H.u0 H.u1 b kn
    (fun j hj => by
      by_contra h
      exact hj (H.top j (by linarith))) mass
  have e1 := H.zero (fun j => (j:ℝ))
  have eQ : P.Qu s D u z = ∑ j ∈ range (n + 1), P.W s D j * u j * j - lat P.t (fun y => P.W s D y * y) z := by rw [Dat.Qu, e1]
  rw [← eQ] at c1 c2
  have ta0 : 0 ≤ P.ta s D z := (sum_nonneg fun j hj => W0 j (by have := mem_range.1 hj; omega)).trans low
  have jk : ∀ j ∈ range (k - P.tt), |(j:ℝ) - k| ≤ 2 * P.w := fun j hj => by
    have h := mem_range.1 hj
    have h1 : (j:ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
    have h2 : (k:ℝ) ≤ s := by exact_mod_cast c
    rw [abs_le]; constructor <;> linarith [wf.m3, Nat.cast_nonneg (α := ℝ) j]
  have lowj : ∑ j ∈ range (k - P.tt), P.W s D j * |(j:ℝ) - k| ≤ 2 * P.w * P.ta s D z := by
    calc _ ≤ ∑ j ∈ range (k - P.tt), P.W s D j * (2 * P.w) := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (jk j hj) (W0 j (by have := mem_range.1 hj; omega))
      _ = 2 * P.w * ∑ j ∈ range (k - P.tt), P.W s D j := by rw [← sum_mul]; ring
      _ ≤ _ := by gcongr
  refine ⟨fun g g1 g2 δ₀ ρ δ₂ δ θ p0 p1 p2 p3 p4 d1 d2 q1 q2 q3 hθ => ?_, by linarith, ?_, ?_⟩
  · have := c1 g g1 g2 δ₀ ρ δ₂ δ p0 p1 p2 p3 p4 d1 d2 q1 (fun y hy hy' => q2 y hy (by linarith)) q3
    rw [H.zero (fun j => g j)]
    refine this.trans ?_
    have δ0 : 0 ≤ δ := by have : 0 ≤ ρ / P.h := by positivity
                          linarith
    have : ∑ j ∈ range (k - P.tt), P.W s D j * (K₂ * δ * |(j:ℝ) - k| + |g j - g k|)
        = K₂ * δ * ∑ j ∈ range (k - P.tt), P.W s D j * |(j:ℝ) - k| + ∑ j ∈ range (k - P.tt), P.W s D j * |g j - g k| := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left lowj (by positivity : 0 ≤ K₂ * δ)
    linarith
  all_goals
    obtain ⟨f0, f1, -⟩ := S.frac_mem ka kb a
    have low1 : ∑ j ∈ range (k - P.tt), P.W s D j * (|(j:ℝ) - k| + 1) ≤ 4 * P.w * P.ta s D z := by
      have e : ∑ j ∈ range (k - P.tt), P.W s D j * (|(j:ℝ) - k| + 1) = ∑ j ∈ range (k - P.tt), P.W s D j * |(j:ℝ) - k| + ∑ j ∈ range (k - P.tt), P.W s D j := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      have := mul_le_mul_of_nonneg_right sm.w1 ta0
      rw [e]; linarith
    have t1 : 1 ≤ P.t := by have := P.t3; omega
  · -- rank `k - 1`
    have := S.ind_part ka kb a (k₀ := k - 1) d W0 H.u0 H.u1 b kn mass (by omega)
    have s1 : ∑ l ∈ range (P.t + 1), P.W s D ((k:ℝ) - 1 - l) * (if k - 1 - l = k - 1 then 1 else 0) = P.W s D (k - 1 : ℕ) := by
      rw [Finset.sum_eq_single 0]
      · rw [Nat.cast_sub (by omega)]; simp
      · intro l hl hne; have := mem_range.1 hl; rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (mem_range.2 (by omega)) h
    have s2 : ∑ l ∈ range (P.t + 1), P.W s D ((k:ℝ) - l) * (if k - l = k - 1 then 1 else 0) = P.W s D (k - 1 : ℕ) := by
      rw [Finset.sum_eq_single 1]
      · rw [Nat.cast_sub (by omega)]; simp
      · intro l hl hne; have := mem_range.1 hl; rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (mem_range.2 (by omega)) h
    rw [s1, s2] at this
    linarith
  · have := S.ind_part ka kb a (k₀ := k) d W0 H.u0 H.u1 b kn mass le_rfl
    have s1 : ∑ l ∈ range (P.t + 1), P.W s D ((k:ℝ) - 1 - l) * (if k - 1 - l = k then 1 else 0) = 0 :=
      sum_eq_zero fun l _ => by rw [if_neg (by omega), mul_zero]
    have s2 : ∑ l ∈ range (P.t + 1), P.W s D ((k:ℝ) - l) * (if k - l = k then 1 else 0) = P.W s D k := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l hl hne; have := mem_range.1 hl; rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (mem_range.2 (by omega)) h
    rw [s1, s2] at this
    have Wk := W0 k kn
    have := mul_le_mul_of_nonneg_right c4 Wk
    linarith
end Corner
