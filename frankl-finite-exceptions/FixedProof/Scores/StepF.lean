module

public import FixedProof.Scores.StepC
public import FixedProof.Scores.StepD
public import FixedProof.Scores.StepE
public import FixedProof.Scores.L45
public import FixedProof.Scores.Round

@[expose] public section

/-! # Proposition 47: the two cases -/

open Finset
open scoped BigOperators Classical
namespace Last
variable {r : ℕ}

theorem step_slab {n m a b : ℕ} (ha : a ≤ m) (hb : m ≤ b) (x : Fin n) : Sc.step m a b x = slab m (m - a) (b - m) x := by
  unfold Sc.step slab
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- Lemma 46 in terms of `slab` -/
theorem lemma46_slab {n m : ℕ} (hm : m ≤ n) {c c₀ : Fin n → ℝ} (hc : MonoSides m c) (h1 : ∀ x, yOf m c₀ x ≤ 5 / 4) :
    ∃ a b : ℕ, a ≤ m ∧ m + b ≤ n ∧ normSq (fun x => c₀ x - slab m a b x) ≤ 2 * ∑ x, (c x - round (c x)) ^ 2 + 10 * normSq (fun x => c x - c₀ x) +
      4 * ∑ x ∈ univ.filter (fun x => yOf m c₀ x < -(1 / 4)), yOf m c₀ x ^ 2 := by
  obtain ⟨a, b, a1, a2, a3, H⟩ := Sc.lemma46 hm hc h1
  refine ⟨m - a, b - m, Nat.sub_le _ _, by omega, ?_⟩
  unfold normSq at H ⊢
  simp only [← step_slab a1 a2]
  exact H

/-- the second case of Proposition 47: scores near the integers give (Step) -/
theorem Cut.round_step {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F) {v : Fin n → ℝ} (hv : MonoSides m v)
    (h1 : ∀ x, yOf m v x ≤ 5 / 4) (h2 : ∀ x, -(1 / 4) ≤ yOf m v x) :
    ∃ a b : ℕ, a ≤ m ∧ m + b ≤ n ∧ normSq (fun x => v x - slab m a b x) ≤ 2 * ∑ x, Sc.dz (v x) := by
  obtain ⟨a, b, a1, a2, a3, H⟩ := Sc.lemma46 (c := v) (c₀ := v) c.mn hv h1
  refine ⟨m - a, b - m, Nat.sub_le _ _, by omega, ?_⟩
  have e1 : normSq (fun x => v x - v x) = 0 := by simp [normSq]
  have e2 : univ.filter (fun x => Sc.ysign m v x < -(1 / 4)) = ∅ := filter_eq_empty_iff.2 fun x _ => not_lt.2 (h2 x)
  rw [e1, e2, sum_empty] at H
  unfold normSq
  simp only [← step_slab a1 a2]
  have e3 : ∑ x, (v x - round (v x)) ^ 2 = ∑ x, Sc.dz (v x) := rfl
  rw [e3] at H; linarith

/-- the twelve moments and the size of the coefficient vector with one constant -/
theorem Cut.moments12 (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → ∀ L : ℕ, transition r m d K F δ₀ ≤ L → (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ 1 →
      ∀ k ∈ Icc 1 12, avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ k) ≤ (C * transition r m d K F δ₀) ^ k := by
  obtain ⟨δ₁, d1, M⟩ := Cut.moments hr
  choose C C0 M using M 1 le_rfl
  refine ⟨δ₁, d1, 1 + ∑ k ∈ range 12, C k, by linarith [sum_nonneg fun k (_ : k ∈ range 12) => (C0 k).le], fun δ₀ δ0 hδ => ?_⟩
  choose c₀ η₀ hc hη0 M using fun k => M k δ₀ δ0 hδ
  refine ⟨(range 12).inf' ⟨0, by decide⟩ η₀, (lt_inf'_iff _).2 fun k _ => hη0 k, fun {n t u d m K h η F} c hη L hL hLH k hk => ?_⟩
  obtain ⟨k1, k2⟩ := mem_Icc.1 hk
  have kr : k - 1 ∈ range 12 := mem_range.2 (by omega)
  have := (M (k - 1) c (hη.trans (inf'_le _ kr)) L hL hLH).1
  rw [show k - 1 + 1 = k by omega] at this
  refine this.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have s1 : C (k - 1) ≤ ∑ k ∈ range 12, C k := single_le_sum (fun j _ => (C0 j).le) kr
  have s0 : 0 ≤ ∑ k ∈ range 12, C k := sum_nonneg fun k _ => (C0 k).le
  calc C (k - 1) ≤ 1 + ∑ k ∈ range 12, C k := by linarith
    _ ≤ _ := le_self_pow₀ (by linarith) (by omega)

/-- numbers for the choice between the two cases -/
theorem case_num {r x E2 h v S C c₀ ε κ δ : ℝ} (r3 : 3 ≤ r) (hh : 0 ≤ h) (hC : 1 ≤ C) (v0 : 0 < v) (hv : 1 / v ≤ 2 * r) (hE : E2 ≤ (C * S) ^ 2) (hE0 : 0 ≤ E2) (c0 : 0 < c₀) (κ0 : 0 < κ)
    (hε : 0 < ε) (ε1 : ε ≤ 1) (e1 : ε * (1 + C ^ 2 * c₀) ≤ κ * c₀) (e2 : 2 * r * C ^ 2 * c₀ + (ε + C ^ 2 * c₀) ≤ δ)
    (H : x ≤ h / v * E2 + ε * (1 + h * (C * S) ^ 2)) : (x ≤ h / v * E2 + κ * h * S ^ 2) ∨ x ≤ δ := by
  have C0 : 0 < C := by linarith
  have r0 : 0 < r := by linarith
  have w0 : 0 ≤ h * S ^ 2 := by positivity
  rcases le_total c₀ (h * S ^ 2) with hc | hc
  · left
    refine H.trans ?_
    have k1 : ε * (1 + h * (C * S) ^ 2) * c₀ ≤ κ * h * S ^ 2 * c₀ := by
      calc _ = ε * (c₀ + C ^ 2 * c₀ * (h * S ^ 2)) := by ring
        _ ≤ ε * (h * S ^ 2 + C ^ 2 * c₀ * (h * S ^ 2)) := by gcongr
        _ = ε * (1 + C ^ 2 * c₀) * (h * S ^ 2) := by ring
        _ ≤ κ * c₀ * (h * S ^ 2) := by gcongr
        _ = _ := by ring
    have := le_of_mul_le_mul_right k1 c0
    linarith
  · right
    refine H.trans (le_trans ?_ e2)
    have k1 : h / v * E2 ≤ 2 * r * C ^ 2 * c₀ := by
      calc _ = 1 / v * (h * E2) := by ring
        _ ≤ 2 * r * (h * (C * S) ^ 2) := by gcongr
        _ = 2 * r * C ^ 2 * (h * S ^ 2) := by ring
        _ ≤ _ := by gcongr
    have k2 : ε * (1 + h * (C * S) ^ 2) ≤ ε + C ^ 2 * c₀ := by
      calc _ = ε + ε * (C ^ 2 * (h * S ^ 2)) := by ring
        _ ≤ ε + 1 * (C ^ 2 * c₀) := by gcongr
        _ = _ := by ring
    linarith

end Last
