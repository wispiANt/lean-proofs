module

public import YAK.Cover
public import YAK.Field
public import YAK.Blowup
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! # Assembly -/

namespace YusterAllK

open Finset
open scoped Classical

lemma final_arith {n s d k K ε u : ℝ} (hn : 0 < n) (hs : 0 < s) (hk : 4 ≤ k) (hd : 100 * k ≤ d)
    (hε : ε = 1 / 300) (hK : K ≤ ε * d) (hsd : s = 108 * k * d ^ 2)
    (hu : n * (s * (s - 1) - s ^ 2 / 2 - k * s - 18 * k * d ^ 2) +
      s * (n * (3 * d - K - 4 / 5 * d - 4 * ε * d)) ≤ u) :
    n * s * (3 * (s - 1) + 13 * d) < 6 * u := by
  subst hε
  have hns : 0 < n * s := mul_pos hn hs
  have h1 : n * (18 * k * d ^ 2) = n * s / 6 := by rw [hsd]; ring
  have h2 := mul_le_mul_of_nonneg_left hK hns.le
  have h3 : 0 < n * s * (d / 10 - 6 * k - 4) := mul_pos hns (by linarith)
  nlinarith

/-- A digraph with weights that beats the bound for closed walks. -/
theorem base (k : ℕ) (hk : 4 ≤ k) : ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (w : V × V → ℕ),
    Nonempty V ∧ (∀ v, ¬ D.Adj v v) ∧ (∀ x : Fin k → V, (∀ i, D.Adj (x i) (x (finRotate k i))) →
      3 * k ≤ ∑ i, w (x i, x (finRotate k i))) ∧ ∑ e, w e < 6 * tau k D := by
  obtain ⟨H, hd⟩ := host_exists (r := 3 * k) (by omega) (show (0 : ℝ) < 1 / 300 by norm_num)
    (100 * k)
  have hd0 : 0 < H.d := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = 108 * k * H.d ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  refine ⟨H.X × Fin s, inferInstance, H.digraph s, H.wt, ⟨(0, ⟨0, hs0⟩)⟩,
    Host.loopless (by omega), Host.walk_weight le_rfl, ?_⟩
  obtain ⟨U, hU, hUc⟩ := exists_cover k (by omega) (H.digraph s)
  have h1 := Host.cover_bound (by omega : 6 ≤ 3 * k) hk hU
  rw [Host.sum_wt, ← hUc]
  have h2 := final_arith (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hs0)
    (by exact_mod_cast hk) (by exact_mod_cast hd) rfl H.K_le (by exact_mod_cast hs) h1
  have h3 : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub hs0, Nat.cast_one]
  rw [← h3] at h2
  exact_mod_cast h2

/-- For every `k ≥ 4` the bound fails by a multiple of `n²` for every large order `n`. -/
theorem gap (k : ℕ) (hk : 4 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ n₀, ∀ n ≥ n₀, ∃ D : Digraph (Fin n),
    (∀ v, ¬ D.Adj v v) ∧ (k : ℝ) * nu k D + c * n ^ 2 ≤ 2 * tau k D := by
  obtain ⟨V, _, D, w, hV, hD, hw, hlt⟩ := base k hk
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Fintype.card_pos
  refine ⟨1 / (12 * N ^ 2), by positivity, 2 * N * N, fun n hn => ?_⟩
  have hm : N ≤ n / (2 * N) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]; linarith
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / (2 * N)) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have h3 : N * q ≤ n := by
    calc N * q ≤ N * (2 * (n / (2 * N))) := Nat.mul_le_mul_left _ h2
      _ = 2 * N * (n / (2 * N)) := by ring
      _ ≤ n := Nat.mul_div_le _ _
  have h4 : n ≤ 2 * N * q := by
    have := Nat.lt_mul_div_succ n (show 0 < 2 * N by omega)
    exact this.le.trans (Nat.mul_le_mul_left _ h1)
  obtain ⟨f⟩ : Nonempty (V × ZMod q ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      rwa [Fintype.card_fin, Fintype.card_prod, ZMod.card, ← hN])
  refine ⟨extend f (blow q D), ?_, ?_⟩
  · rintro v ⟨a, b, h, h5, h6⟩
    obtain rfl := f.injective (h5.trans h6.symm)
    exact hD _ h
  have h5 := (Nat.mul_le_mul_left (3 * k) (extend_nu_le f (blow q D) k)).trans
    (blow_nu_le (q := q) w (3 * k) hw)
  have h6 := (tau_le_blow (q := q) (by omega : 0 < k) hD (by omega)).trans
    (tau_le_extend f (blow q D) k (by omega))
  have h7 : 3 * (k * nu k (extend f (blow q D))) + q ^ 2 ≤ 6 * tau k (extend f (blow q D)) := by
    nlinarith [Nat.mul_le_mul_left (q ^ 2) (Nat.succ_le_of_lt hlt)]
  have h8 : 3 * ((k : ℝ) * nu k (extend f (blow q D))) + q ^ 2 ≤
      6 * tau k (extend f (blow q D)) := by exact_mod_cast h7
  have h9 : (n : ℝ) ≤ 2 * N * q := by exact_mod_cast h4
  have h10 : 1 / (12 * (N : ℝ) ^ 2) * n ^ 2 ≤ q ^ 2 / 3 := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    calc (n : ℝ) ^ 2 ≤ (2 * N * q) ^ 2 := pow_le_pow_left₀ (by positivity) h9 2
      _ = _ := by ring
  linarith

end YusterAllK
