module

public import FixedProof.Close.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace

namespace LastClose

/-! ## Parameter bounds from `Last.Data r` and `w ≥ 8 * t` -/

lemma data_n_pos {r : ℕ} (x : Last.Data r) : 0 < x.n := by
  have := x.ht; have := x.htd; omega

lemma data_r_pos {r : ℕ} (x : Last.Data r) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · have := x.hd; have := data_n_pos x; omega
  · exact h

lemma data_u_real {r : ℕ} (x : Last.Data r) : (x.u : ℝ) + x.n = r * x.d := by
  have : x.u + x.n = r * x.d := by have := x.hd; unfold Last.Data.u; omega
  exact_mod_cast this

lemma data_p_eq {r : ℕ} (x : Last.Data r) : x.p = 1 / (r : ℝ) + x.u / (r * x.n) := by
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hr : (0 : ℝ) < r := by exact_mod_cast data_r_pos x
  have hu := data_u_real x
  unfold Last.Data.p; field_simp; linarith

lemma data_p_ge {r : ℕ} (x : Last.Data r) : 1 / (r : ℝ) ≤ x.p := by
  rw [data_p_eq]; linarith [show (0 : ℝ) ≤ x.u / (r * x.n) by positivity]

lemma data_w_pos {r : ℕ} (x : Last.Data r) : 0 < x.w := by
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  unfold Last.Data.w; positivity

lemma data_w_le_half_n {r : ℕ} (x : Last.Data r) : x.w ≤ (x.n : ℝ) / 2 := by
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hd : 0 < 2 * (x.t : ℝ) + x.u := by linarith
  unfold Last.Data.w; rw [div_le_div_iff₀ hd (by norm_num)]; nlinarith

lemma data_sub_w_eq {r : ℕ} (x : Last.Data r) :
    (x.n : ℝ) - x.w = x.w * ((x.t : ℝ) + x.u) / x.t := by
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
  have hd : 0 < 2 * (x.t : ℝ) + x.u := by linarith
  unfold Last.Data.w; field_simp; ring

lemma data_sub_w_pos {r : ℕ} (x : Last.Data r) : 0 < (x.n : ℝ) - x.w := by
  have := data_w_pos x; have := data_w_le_half_n x; linarith

lemma data_p_le {r : ℕ} (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) :
    x.p ≤ 1 / (r : ℝ) + 1 / (8 * (r : ℝ)) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast data_r_pos x
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
  have hd : 0 < 2 * (x.t : ℝ) + x.u := by linarith
  have hw_eq : x.w * (2 * (x.t : ℝ) + x.u) = x.n * x.t := by
    unfold Last.Data.w; field_simp
  have h1 : (x.u : ℝ) / (r * x.n) ≤ 1 / (8 * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 8 * (x.t : ℝ) * (x.u : ℝ) ≤ x.n * x.t := by nlinarith
    nlinarith
  rw [data_p_eq]; linarith

lemma data_p_le_three_eighths {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r)
    (hw : 8 * (x.t : ℝ) ≤ x.w) : x.p ≤ 3 / 8 := by
  have h1 := data_p_le x hw
  have hrr : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have : 1 / (r : ℝ) + 1 / (8 * (r : ℝ)) = 9 / (8 * r) := by field_simp; ring
  rw [this] at h1
  calc x.p ≤ 9 / (8 * r) := h1
    _ ≤ 3 / 8 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma sig_pos {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) :
    0 < sig x := by
  have h1 := data_p_ge x
  have h2 := data_p_le_three_eighths hr x hw
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold sig; apply sqrt_pos.mpr
  have : 0 < x.p := lt_of_lt_of_le (by positivity) h1
  nlinarith

lemma sig_ge {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) :
    √(1 / (2 * (r : ℝ))) ≤ sig x := by
  have h1 := data_p_ge x
  have h2 := data_p_le_three_eighths hr x hw
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold sig; apply sqrt_le_sqrt
  have : 1 / (2 * (r : ℝ)) = (1 / r) * (1 / 2) := by field_simp
  rw [this]
  have hp1 : 1 / 2 ≤ 1 - x.p := by linarith
  exact mul_le_mul h1 hp1 (by norm_num) (le_trans (by positivity) h1)

lemma sig_le_half {r : ℕ} (x : Last.Data r) : sig x ≤ 1 / 2 := by
  unfold sig
  have : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [← this]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg (x.p - 1 / 2)])

lemma data_z_pos {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) :
    0 < x.z := by
  have h1 := data_p_ge x
  have h2 := data_p_le_three_eighths hr x hw
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hp : 0 < x.p := lt_of_lt_of_le (by positivity) h1
  have hp1 : 0 < 1 - x.p := by linarith
  unfold Last.Data.z; positivity

lemma data_z_eq_sig {r : ℕ} (x : Last.Data r) :
    x.z = 2 * √((x.t : ℝ) * (x.t + x.u)) / (r * sig x * √(x.n : ℝ)) := by
  have h1 := data_p_ge x
  have h2 : x.p ≤ 1 := by
    have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
    unfold Last.Data.p
    exact (div_le_one hn).mpr (by have := x.htd; exact_mod_cast (by omega : x.d ≤ x.n))
  have hpp : 0 ≤ x.p * (1 - x.p) := by
    have hp0 : 0 ≤ x.p := le_trans (by positivity) h1
    nlinarith
  unfold Last.Data.z sig
  rw [Real.sqrt_mul hpp]; ring

lemma data_z_le {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) :
    x.z ≤ 2 * (x.t : ℝ) / (r * sig x * √x.w) := by
  have hsig := sig_pos hr x hw
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hw0 := data_w_pos x
  rw [data_z_eq_sig]
  have htu : (x.t : ℝ) + x.u ≤ x.n * x.t / x.w := by
    have hw_eq : x.w * (2 * (x.t : ℝ) + x.u) = x.n * x.t := by
      unfold Last.Data.w; field_simp
    rw [le_div_iff₀ hw0]; nlinarith
  have hsq : √((x.t : ℝ) * (x.t + x.u)) ≤ x.t * √(x.n / x.w) := by
    have : x.t * √(x.n / x.w) = √((x.t : ℝ) ^ 2 * (x.n / x.w)) := by
      rw [sqrt_mul (sq_nonneg _), sqrt_sq ht.le]
    rw [this]; apply sqrt_le_sqrt
    calc (x.t : ℝ) * (x.t + x.u) ≤ x.t * (x.n * x.t / x.w) := by gcongr
      _ = (x.t : ℝ) ^ 2 * (x.n / x.w) := by ring
  calc 2 * √((x.t : ℝ) * (x.t + x.u)) / (r * sig x * √(x.n : ℝ))
      ≤ 2 * (x.t * √(x.n / x.w)) / (r * sig x * √(x.n : ℝ)) := by gcongr
    _ = 2 * x.t / (r * sig x * √x.w) := by
        rw [sqrt_div hn.le]
        have hsn : √(x.n : ℝ) ≠ 0 := (sqrt_pos.mpr hn).ne'
        have hsw : √x.w ≠ 0 := (sqrt_pos.mpr hw0).ne'
        field_simp

lemma data_z_ge {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) :
    2 * (x.t : ℝ) / (r * √x.w) ≤ x.z := by
  have hsig := sig_pos hr x hw
  have hsig2 := sig_le_half x
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
  have hn : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hw0 := data_w_pos x
  rw [data_z_eq_sig]
  have htu : x.n * x.t / (2 * x.w) ≤ (x.t : ℝ) + x.u := by
    have hw_eq : x.w * (2 * (x.t : ℝ) + x.u) = x.n * x.t := by
      unfold Last.Data.w; field_simp
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsq : x.t * √(x.n / (2 * x.w)) ≤ √((x.t : ℝ) * (x.t + x.u)) := by
    have : x.t * √(x.n / (2 * x.w)) = √((x.t : ℝ) ^ 2 * (x.n / (2 * x.w))) := by
      rw [sqrt_mul (sq_nonneg _), sqrt_sq ht.le]
    rw [this]; apply sqrt_le_sqrt
    calc (x.t : ℝ) ^ 2 * (x.n / (2 * x.w)) = x.t * (x.n * x.t / (2 * x.w)) := by ring
      _ ≤ x.t * (x.t + x.u) := by gcongr
  have hden : r * sig x * √(x.n : ℝ) ≤ r * (1 / 2) * √(x.n : ℝ) := by gcongr
  have hsqrt_half : (1 / 2 : ℝ) ≤ √(1 / 2 : ℝ) := by
    have h1 : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    exact h2.symm.trans_le (sqrt_le_sqrt h1)
  calc 2 * (x.t : ℝ) / (r * √x.w)
      ≤ 2 * (x.t * √(1 / 2)) / (r * (1 / 2) * √x.w) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos_rw : 0 < (r : ℝ) * √x.w := mul_pos hrr (sqrt_pos.mpr hw0)
        nlinarith [mul_pos ht hpos_rw]
    _ = 2 * (x.t * √(x.n / (2 * x.w))) / (r * (1 / 2) * √(x.n : ℝ)) := by
        rw [show (x.n : ℝ) / (2 * x.w) = (1 / 2) * (x.n / x.w) by ring,
          sqrt_mul (by norm_num), sqrt_div hn.le]
        have hsn : √(x.n : ℝ) ≠ 0 := (sqrt_pos.mpr hn).ne'
        have hsw : √x.w ≠ 0 := (sqrt_pos.mpr hw0).ne'
        field_simp
    _ ≤ 2 * √((x.t : ℝ) * (x.t + x.u)) / (r * sig x * √(x.n : ℝ)) := by gcongr

lemma data_m_bounds {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) {K : ℕ}
    (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w)
    (hm : |(x.m K : ℝ) - x.w| ≤ r) :
    0 < x.m K ∧ x.m K < x.n ∧ K ≤ x.d ∧ x.d - K ≤ x.n - x.m K ∧
      x.w / 2 ≤ x.m K ∧ ((x.n : ℝ) - x.w) / 2 ≤ (x.n : ℝ) - x.m K := by
  have hm_lo : x.w - r ≤ x.m K := by linarith [(abs_le.mp hm).1]
  have hm_hi : (x.m K : ℝ) ≤ x.w + r := by linarith [(abs_le.mp hm).2]
  have hwh := data_w_le_half_n x
  have hnw : x.w ≤ (x.n : ℝ) - x.w := by linarith
  have hm_half : x.w / 2 ≤ x.m K := by linarith
  have hnm_half : ((x.n : ℝ) - x.w) / 2 ≤ (x.n : ℝ) - x.m K := by linarith
  have hm_pos : 0 < x.m K := by
    have : (0 : ℝ) < x.m K := by linarith [data_w_pos x]
    exact_mod_cast this
  have hnw_ge : 8 * ((x.t : ℝ) + x.u) ≤ (x.n : ℝ) - x.w := by
    rw [data_sub_w_eq]
    have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
    rw [le_div_iff₀ ht]; nlinarith
  have hm_lt : x.m K < x.n := by
    have : (x.m K : ℝ) < x.n := by
      have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
      have hu : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hKd : K ≤ x.d := by
    have h1 : (x.m K : ℝ) = x.t + r * K := by unfold Last.Data.m; push_cast; rfl
    have hu := data_u_real x
    have h2 : (r : ℝ) * K ≤ r * x.d := by
      have ht : (0 : ℝ) < x.t := by exact_mod_cast x.ht
      have hu0 : (0 : ℝ) ≤ x.u := Nat.cast_nonneg _
      have : (x.m K : ℝ) < x.n := by exact_mod_cast hm_lt
      linarith
    have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have : (K : ℝ) ≤ x.d := by nlinarith
    exact_mod_cast this
  have hdK : x.d - K ≤ x.n - x.m K := by
    have h1 : (x.m K : ℝ) = x.t + r * K := by unfold Last.Data.m; push_cast; rfl
    have hu := data_u_real x
    have hrr : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have htu : (0 : ℝ) ≤ x.t + x.u := by positivity
    have hreal : (x.d : ℝ) - K ≤ (x.n : ℝ) - x.m K := by
      have hdiff : (r : ℝ) * (((x.n : ℝ) - x.m K) - ((x.d : ℝ) - K)) =
          ((r : ℝ) - 1) * ((x.n : ℝ) - x.m K) - ((x.t : ℝ) + x.u) := by linarith
      have : 0 ≤ ((r : ℝ) - 1) * ((x.n : ℝ) - x.m K) - ((x.t : ℝ) + x.u) := by nlinarith
      nlinarith
    have hnat : ((x.d - K : ℕ) : ℝ) ≤ ((x.n - x.m K : ℕ) : ℝ) := by
      rw [Nat.cast_sub hKd, Nat.cast_sub hm_lt.le]; exact hreal
    exact_mod_cast hnat
  exact ⟨hm_pos, hm_lt, hKd, hdK, hm_half, hnm_half⟩

lemma block_nonempty {n d m K : ℕ} (hmn : m ≤ n) (hKm : K ≤ m) (hKd : K ≤ d)
    (hdK : d - K ≤ n - m) : (Last.block n d m K).Nonempty := by
  have h1 : (Last.inside n m).card = m := card_inside hmn
  have h2 : (Last.inside n m)ᶜ.card = n - m := by
    rw [card_compl, Fintype.card_fin, h1]
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (h1 ▸ hKm)
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq (h2 ▸ hdK)
  have hdisj : Disjoint A B :=
    disjoint_compl_right.mono hAsub hBsub
  refine ⟨A ∪ B, ?_⟩
  simp only [Last.block, Last.ball, mem_filter, mem_univ, true_and]
  refine ⟨by rw [card_union_of_disjoint hdisj, hAcard, hBcard]; omega, ?_⟩
  have hcap : (A ∪ B) ∩ Last.inside n m = A := by
    ext y; simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hy | hy, hym⟩
      · exact hy
      · exfalso; exact (mem_compl.mp (hBsub hy)) hym
    · intro hy; exact ⟨Or.inl hy, hAsub hy⟩
  rw [hcap, hAcard]

end LastClose
