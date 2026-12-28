module

public import FixedProof.Step.Drift
public import FixedProof.Step.Defs
public import FixedProof.Greedy.Lemma33
public import FixedProof.Greedy.Lemma32C

@[expose] public section

/-! Lemmas 31 to 33 at a cut: the numbers of §10, and the tilt with the vector of Lemma 34. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem cap_sq (m : ℕ) {e : ℝ} (e1 : e ≤ 1) (c : Fin n → ℝ) (x : Fin n) : cap m e c x ^ 2 ≤ 4 * c x ^ 2 := by
  rw [cap_eq]
  split
  · rcases min_choice (1 - e) (2 * c x) with h | h <;> rw [h]
    · have := min_eq_left_iff.mp h; nlinarith
    · linarith [show (2 * c x) ^ 2 = 4 * c x ^ 2 by ring]
  · rcases max_choice (-(1 - e)) (2 * c x) with h | h <;> rw [h]
    · have := max_eq_left_iff.mp h; nlinarith
    · linarith [show (2 * c x) ^ 2 = 4 * c x ^ 2 by ring]

theorem cap_normSq (m : ℕ) {e : ℝ} (e1 : e ≤ 1) (c : Fin n → ℝ) : normSq (cap m e c) ≤ 4 * normSq c := by
  unfold normSq; rw [mul_sum]; exact sum_le_sum fun x _ => cap_sq m e1 c x

namespace Cut

theorem t_small (c : Cut r n t u d m K h η F) : (t : ℝ) ≤ m / 50 ∧ (t : ℝ) + u ≤ 2 * (r * h) * (n - m) ∧ (49 / 50 : ℝ) * (m / r) ≤ K := by
  have r3 := c.r3; have m0 := c.m0'; have hh := c.hh; have η1 := c.η1; have N0 := c.N0'
  have r0 : (0 : ℝ) < r := by linarith
  have rη : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη r0.le).trans c.hη
  have t1 : (t : ℝ) ≤ m / 50 := by
    calc (t : ℝ) ≤ (1 + η) * (r * h) * m := c.t_le
      _ ≤ (1 + 1) * (1 / 100) * m := by gcongr; linarith
      _ = _ := by ring
  refine ⟨t1, ?_, ?_⟩
  · calc (t : ℝ) + u ≤ (1 + η) * (r * h) * (n - m) := c.tu_le
      _ ≤ 2 * (r * h) * (n - m) := by gcongr; linarith
  · rw [c.Kr]; have : (t : ℝ) / r ≤ m / 50 / r := by gcongr
    have : (m : ℝ) / 50 / r = 1 / 50 * (m / r) := by ring
    linarith

/-- the numbers of §10 -/
theorem frame (c : Cut r n t u d m K h η F) (hη : 200 * (r : ℝ) ^ 3 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (h1 : (((r - 1) * L : ℕ) : ℝ) * (200 * r ^ 2) ≤ m) :
    Frame r n t u d m K L := by
  have r3 := c.r3; have m0 := c.m0'; have hh := c.hh; have η1 := c.η1; have N0 := c.N0'; have η0 := c.η0
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨t1, t2, t3⟩ := c.t_small
  have r9 : (9 : ℝ) ≤ r ^ 2 := by nlinarith
  have m1 := c.m_sq
  have big : 200 * (r : ℝ) ^ 3 ≤ m := by
    have h2 : (200 * (r : ℝ) ^ 3 * η) * (η * m) ≤ 1 * (η * m) := by gcongr
    have h3 : 200 * (r : ℝ) ^ 3 * 1 ≤ 200 * r ^ 3 * (η ^ 2 * m) := by gcongr
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((r : ℝ) + 2) * (((r - 1) * L : ℕ) + r) := ⟨_, rfl⟩
  have X1 : X ≤ m / (50 * r) := by
    rw [hX, le_div_iff₀ (by positivity)]
    have a1 : ((r : ℝ) + 2) ≤ 2 * r := by linarith
    calc ((r : ℝ) + 2) * (((r - 1) * L : ℕ) + r) * (50 * r) ≤ (2 * (r : ℝ)) * (((r - 1) * L : ℕ) + r) * (50 * r) := by gcongr
      _ = (((r - 1) * L : ℕ) : ℝ) * (200 * r ^ 2) / 2 + (200 * r ^ 3) / 2 := by ring
      _ ≤ m := by linarith
  have mr : (m : ℝ) / (50 * r) = 1 / 50 * (m / r) := by field_simp
  have q0 : (0 : ℝ) < m / r := by positivity
  have hrη : r * h ≤ 1 / (200 * r) := by
    rw [le_div_iff₀ (by positivity)]
    calc r * h * (200 * r) ≤ r * η * (200 * r) := by gcongr; exact c.hhη
      _ = 200 * r ^ 2 * η := by ring
      _ ≤ 200 * r ^ 3 * η := by gcongr <;> [linarith; norm_num]
      _ ≤ 1 := hη
  refine ⟨c.hr, c.hm, c.hu, c.ht, hL, ?_, ?_, ?_⟩
  · have : ((r : ℝ) + 2) * (((r - 1) * L : ℕ) + r) ≤ K := by rw [← hX]; linarith
    exact_mod_cast this
  · have hN := c.hN
    have a1 : (m : ℝ) / r ≤ 2 * ((n - m) / r) := by rw [← mul_div_assoc]; gcongr; nlinarith
    have a2 : (t : ℝ) + u ≤ 1 / 100 * ((n - m) / r) := by
      calc _ ≤ 2 * (r * h) * (n - m) := t2
        _ ≤ 2 * (1 / (200 * r)) * (n - m) := by gcongr
        _ = _ := by field_simp; norm_num
    have a3 : (0 : ℝ) ≤ (t + u) / r := by positivity
    have a4 := c.dKr
    have a5 : (0 : ℝ) < (n - m) / r := by positivity
    have : ((r : ℝ) + 2) * (((r - 1) * L : ℕ) + r) + (u + t) + K ≤ d := by rw [← hX]; linarith
    have : (r + 2) * ((r - 1) * L + r) + (u + t) + K ≤ d := by exact_mod_cast this
    omega
  · have := c.hmr
    have : (t : ℝ) ≤ r * K := by linarith
    exact_mod_cast this

/-- the tilt is admissible, with `κ = 2 r h` and `β` a multiple of `S H` -/
theorem mildly (c : Cut r n t u d m K h η F) {φ : Fin n → ℝ} {e G S : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) (hS : 1 ≤ S) (hG : 0 ≤ G)
    (h1 : ∀ x : Fin n, x.val < m → φ x ≤ 1 - e) (h2 : ∀ x : Fin n, ¬ x.val < m → -1 + e ≤ φ x) (hφ : √(normSq φ) ≤ G * S)
    (hβ : 20 * r * (2 * r * (1 + G) * (S * HH h m)) ≤ e) : Mildly r n t u m φ e (2 * r * h) (2 * r * (1 + G) * (S * HH h m)) := by
  have r3 := c.r3; have m0 := c.m0'; have hh := c.hh; have η1 := c.η1; have N0 := c.N0'; have hN := c.hN; have H0 := c.HH0
  have r0 : (0 : ℝ) < r := by linarith
  have ph : h ≤ HH h m := c.h_le_HH
  have PH : 1 ≤ HH h m * √(m : ℝ) := by have := c.P_le_HH; rwa [div_le_iff₀ c.P0] at this
  have t2 := c.t_small.2.1
  have base : √(normSq φ) ≤ (1 + G) * S * (HH h m * √(m : ℝ)) := by
    calc _ ≤ G * S := hφ
      _ ≤ (1 + G) * S * 1 := by nlinarith
      _ ≤ _ := by gcongr
  have pos : 0 ≤ (1 + G) * S * (HH h m * √(m : ℝ)) := by positivity
  refine ⟨e0, e1, h1, h2, ?_, ?_, by positivity, ?_, hβ, ?_, ?_⟩
  · calc ((t - 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
      _ ≤ (1 + η) * (r * h) * m := c.t_le
      _ ≤ 2 * r * h * m := by rw [mul_assoc 2 (r : ℝ) h]; gcongr; linarith
  · rw [c.N_cast]
    calc ((u + t - 1 : ℕ) : ℝ) ≤ (u + t : ℕ) := by exact_mod_cast Nat.sub_le _ _
      _ = t + u := by push_cast; ring
      _ ≤ _ := by linarith
  · calc _ ≤ 2 * r * h * (S + G * S) := by gcongr
      _ = 2 * r * (1 + G) * (S * h) := by ring
      _ ≤ _ := by gcongr
  · refine base.trans ?_
    calc _ = 1 * ((1 + G) * S * (HH h m * √(m : ℝ))) := by ring
      _ ≤ (2 * r) * ((1 + G) * S * (HH h m * √(m : ℝ))) := by gcongr; linarith
      _ = _ := by ring
  · have s2 : √(m : ℝ) ≤ 2 * √((n - m : ℕ) : ℝ) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm, ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_; rw [c.N_cast]; nlinarith
    refine base.trans ?_
    calc _ ≤ (1 + G) * S * (HH h m * (2 * √((n - m : ℕ) : ℝ))) := by gcongr
      _ = 2 * ((1 + G) * S * (HH h m * √((n - m : ℕ) : ℝ))) := by ring
      _ ≤ (2 * r) * ((1 + G) * S * (HH h m * √((n - m : ℕ) : ℝ))) := by gcongr; linarith
      _ = _ := by ring

/-- no designation is exceptional for a feasible family -/
theorem no_exc (c : Cut r n t u d m K h η F) {B L : ℕ} (hn : m + (u + t - 1) ≤ n) (htm : t - 1 ≤ m) {rep : Finset ℕ} (hrep : ∃ i < r, i ∈ rep)
    (g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    dmean n m t u (fun H R => by classical exact if (Test.ofFamily m d K B L F c.shifted).NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ 0 := by
  classical
  unfold dmean
  refine le_of_eq ((avg_congr fun σ _ => ?_).trans (avg_const 0))
  have h1 : (σ • holes n m t).card = t - 1 := by rw [card_smul', card_holes htm c.mn c.ht]
  have h2 : Disjoint (σ • holes n m t) (σ • reps n (u + t - 1)) := by
    rw [disjoint_left]; intro x hx hy
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [mem_smul'] at hx hy
    simp only [holes, reps, mem_filter, mem_univ, true_and] at hx hy; omega
  have := noPartition_ofFamily (m := m) (d := d) (K := K) (B := B) (L := L) c.shifted c.feasible c.ht hrep h1 h2
  simp only [this, if_true, zero_mul]

end Cut
end Last
