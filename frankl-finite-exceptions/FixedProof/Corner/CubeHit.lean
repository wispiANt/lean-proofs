module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import FixedProof.LargeT.Atoms
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! A maximal inequality for the first `y` labels of a sequence, for all `y` at once, by induction on the length,
and the second order bound for the exponential moment of one label. -/
open Finset
namespace Corner.Cube
open LargeT

/-- the first `y` labels of the sequence `e` -/
def seg (e : ℕ → ℕ) (y : ℕ) : Finset ℕ := (range y).image e

theorem seg_succ (e : ℕ → ℕ) (y : ℕ) : seg e (y + 1) = insert (e 0) (seg (e ∘ Nat.succ) y) := by
  ext x
  simp only [seg, mem_image, mem_range, mem_insert, Function.comp]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | i
    · exact Or.inl rfl
    · exact Or.inr ⟨i, by omega, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨i + 1, by omega, rfl⟩

theorem sum_pw_one (I : Finset ℕ) (p : ℕ → ℝ) : ∑ A ∈ I.powerset, pw I p A = 1 := by
  have := sum_pw_mul I p fun _ => 1
  simpa using this

theorem pw_ins {I : Finset ℕ} {a : ℕ} (ha : a ∉ I) (p : ℕ → ℝ) {J : Finset ℕ} (hJ : J ⊆ I) :
    pw (insert a I) p J = (1 - p a) * pw I p J ∧ pw (insert a I) p (insert a J) = p a * pw I p J := by
  unfold pw
  rw [prod_insert ha, prod_insert ha, ite_eq_right (fun h => ha (hJ h)), ite_eq_left (mem_insert_self _ _)]
  refine ⟨rfl, ?_⟩
  congr 1
  refine prod_congr rfl fun x hx => ?_
  have : x ≠ a := fun h => ha (h ▸ hx)
  simp [this]

open Classical in
/-- the weight of the subsets that cross the line `B + κ y ≤ θ (number of the first y labels)` for some `y ≤ N` -/
theorem hit {q θ κ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (hκ : 1 - q + q * Real.exp θ ≤ Real.exp κ) (N : ℕ) :
    ∀ (e : ℕ → ℕ) (B : ℝ), Set.InjOn e (range N) →
    ∑ J ∈ (seg e N).powerset, pw (seg e N) (fun _ => q) J *
      (if ∃ y ≤ N, B + κ * y ≤ θ * (J ∩ seg e y).card then 1 else 0) ≤ Real.exp (-B) := by
  have triv : ∀ (N : ℕ) (e : ℕ → ℕ) (B : ℝ), B ≤ 0 → ∑ J ∈ (seg e N).powerset, pw (seg e N) (fun _ => q) J *
      (if ∃ y ≤ N, B + κ * y ≤ θ * (J ∩ seg e y).card then 1 else 0) ≤ Real.exp (-B) := by
    intro N e B hB
    calc _ ≤ ∑ J ∈ (seg e N).powerset, pw (seg e N) (fun _ => q) J := by
          refine sum_le_sum fun J _ => ?_
          have := pw_nonneg (I := seg e N) (p := fun _ => q) (fun _ _ => ⟨q0, q1⟩) J
          split <;> simp [this]
      _ = 1 := sum_pw_one _ _
      _ ≤ _ := Real.one_le_exp (by linarith)
  induction N with
  | zero =>
    intro e B _
    rcases le_or_gt B 0 with hB | hB
    · exact triv 0 e B hB
    · have : seg e 0 = ∅ := rfl
      have h2 : ¬ ∃ y ≤ 0, B + κ * (y:ℕ) ≤ θ * ((∅ : Finset ℕ) ∩ seg e y).card := by
        rintro ⟨y, hy, h⟩
        obtain rfl : y = 0 := by omega
        simp at h; linarith
      rw [this, powerset_empty, sum_singleton, ite_eq_right h2, mul_zero]; positivity
  | succ N ih =>
    intro e B he
    rcases le_or_gt B 0 with hB | hB
    · exact triv _ e B hB
    have he' : Set.InjOn (e ∘ Nat.succ) (range N) := fun x hx y hy h => by
      have hx := mem_range.mp hx; have hy := mem_range.mp hy
      have := he (mem_coe.mpr (mem_range.mpr (show x + 1 < N + 1 by omega)))
        (mem_coe.mpr (mem_range.mpr (show y + 1 < N + 1 by omega))) h
      omega
    have ha : ∀ y ≤ N, e 0 ∉ seg (e ∘ Nat.succ) y := fun y hy h => by
      obtain ⟨i, hi, h⟩ := mem_image.mp h
      have hi := mem_range.mp hi
      have := he (mem_coe.mpr (mem_range.mpr (show i + 1 < N + 1 by omega)))
        (mem_coe.mpr (mem_range.mpr (show 0 < N + 1 by omega))) h
      omega
    have ha' := ha N le_rfl
    rw [seg_succ, sum_powerset_insert ha']
    have p0 := fun J => pw_nonneg (I := seg (e ∘ Nat.succ) N) (p := fun _ => q) (fun _ _ => ⟨q0, q1⟩) J
    have s1 := ih (e ∘ Nat.succ) (B + κ) he'
    have s2 := ih (e ∘ Nat.succ) (B + κ - θ) he'
    have t1 : ∑ J ∈ (seg (e ∘ Nat.succ) N).powerset, pw (insert (e 0) (seg (e ∘ Nat.succ) N)) (fun _ => q) J *
        (if ∃ y ≤ N + 1, B + κ * (y:ℕ) ≤ θ * (J ∩ seg e y).card then (1:ℝ) else 0) ≤ (1 - q) * Real.exp (-(B + κ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s1 (by linarith))
      rw [mul_sum]
      refine sum_le_sum fun J hJ => ?_
      have hJ := mem_powerset.mp hJ
      rw [(pw_ins ha' _ hJ).1, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (p0 J)) (by linarith)
      split
      · next h =>
        obtain ⟨y, hy, h⟩ := h
        rw [ite_eq_left]
        rcases y with _ | y
        · simp [seg] at h; linarith
        · refine ⟨y, by omega, ?_⟩
          rw [seg_succ, inter_insert_of_notMem fun h => ha' (hJ h)] at h
          push_cast at h; linarith
      · positivity
    have t2 : ∑ J ∈ (seg (e ∘ Nat.succ) N).powerset, pw (insert (e 0) (seg (e ∘ Nat.succ) N)) (fun _ => q) (insert (e 0) J) *
        (if ∃ y ≤ N + 1, B + κ * (y:ℕ) ≤ θ * ((insert (e 0) J) ∩ seg e y).card then (1:ℝ) else 0) ≤ q * Real.exp (-(B + κ - θ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s2 q0)
      rw [mul_sum]
      refine sum_le_sum fun J hJ => ?_
      have hJ := mem_powerset.mp hJ
      rw [(pw_ins ha' _ hJ).2, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (p0 J)) q0
      split
      · next h =>
        obtain ⟨y, hy, h⟩ := h
        rw [ite_eq_left]
        rcases y with _ | y
        · simp [seg] at h; linarith
        · refine ⟨y, by omega, ?_⟩
          rw [seg_succ, ← insert_inter_distrib, card_insert_of_notMem fun h => ha' (hJ (mem_inter.mp h).1)] at h
          push_cast at h; linarith
      · positivity
    refine (add_le_add t1 t2).trans ?_
    calc _ = Real.exp (-B) * (Real.exp (-κ) * (1 - q + q * Real.exp θ)) := by
          rw [show -(B + κ) = -B + -κ by ring, show -(B + κ - θ) = -B + -κ + θ by ring, Real.exp_add _ θ, Real.exp_add]; ring
      _ ≤ Real.exp (-B) * (Real.exp (-κ) * Real.exp κ) := by gcongr
      _ = _ := by rw [← Real.exp_add]; simp

/-- the exponential moment of one label, exact up to third order in the worst case `q = 1/2` -/
theorem one_label3 {q θ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (h : |θ| ≤ 1 / 10) :
    1 - q + q * Real.exp θ ≤ Real.exp (q * θ + θ ^ 2 / 8 + |θ| ^ 3) := by
  obtain ⟨s, hs⟩ : ∃ s, s = |θ| := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ abs_nonneg _
  have e2 : θ ^ 2 = s ^ 2 := by rw [hs, sq_abs]
  obtain ⟨a1, a2⟩ := abs_le.mp (hs ▸ le_rfl : |θ| ≤ s)
  rw [← hs] at h ⊢
  have B : ∀ x : ℝ, |x| ≤ 1 → |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (2 / 9) := fun x hx => by
    have := Real.exp_bound hx (n := 3) (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
    norm_num at this ⊢
    exact this
  have h1 := (abs_le.mp (B θ (by rw [← hs]; linarith))).2
  rw [← hs, e2] at h1
  obtain ⟨g, hg⟩ : ∃ g, g = s ^ 2 / 8 + s ^ 3 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have g1 : g ≤ s * (9 / 400) := by rw [hg]; nlinarith [mul_nonneg s0 (show 0 ≤ 1 / 10 - s by linarith), mul_nonneg (sq_nonneg s) (show 0 ≤ 1 / 10 - s by linarith)]
  have u1 : |q * θ + g| ≤ s * (409 / 400) := by
    have := mul_le_mul_of_nonneg_left a2 q0; have := mul_le_mul_of_nonneg_left a1 q0; have := mul_le_mul_of_nonneg_right q1 s0
    rw [abs_le]; constructor <;> linarith
  have h2 := (abs_le.mp (B (q * θ + g) (by linarith))).1
  have h3 : |q * θ + g| ^ 3 ≤ s ^ 3 * (409 / 400) ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) u1 3
  rw [show q * θ + θ ^ 2 / 8 + s ^ 3 = q * θ + g by rw [hg, e2]; ring]
  have h4 := mul_le_mul_of_nonneg_left h1 q0
  have s3 : 0 ≤ s ^ 3 := by positivity
  have h5 : q * (s ^ 3 * (2 / 9)) ≤ s ^ 3 * (2 / 9) := mul_le_of_le_one_left (by positivity) q1
  have h6 : (q * θ + g) ^ 2 / 2 ≥ q ^ 2 * s ^ 2 / 2 - g * s := by
    have h7 : -(g * s) ≤ g * (q * θ) := by
      have : -s ≤ q * θ := by
        have := mul_le_mul_of_nonneg_left a1 q0; have := mul_le_mul_of_nonneg_right q1 s0; linarith
      have := mul_le_mul_of_nonneg_left this g0; linarith
    have : (q * θ + g) ^ 2 / 2 = q ^ 2 * θ ^ 2 / 2 + g * (q * θ) + g ^ 2 / 2 := by ring
    rw [this, e2]; have := sq_nonneg g; linarith
  have h8 : g * s ≤ s ^ 3 * (9 / 40) := by
    rw [hg]; have := mul_le_mul_of_nonneg_left h s3; nlinarith
  have h9 : q * (s ^ 2 / 2) ≤ s ^ 2 / 8 + q ^ 2 * s ^ 2 / 2 := by nlinarith [mul_nonneg (sq_nonneg (2 * q - 1)) (sq_nonneg s)]
  have : g = s ^ 2 / 8 + s ^ 3 := hg
  norm_num at h3
  linarith

/-- the last labels of `[m]`, from the top -/
theorem seg_in {m y : ℕ} (h : y ≤ m) : seg (fun i => m - 1 - i) y = Ico (m - y) m := by
  ext x; simp only [seg, mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro hx; exact ⟨m - 1 - x, by omega, by omega⟩

theorem seg_in_inj {m N : ℕ} (h : N ≤ m) : Set.InjOn (fun i => m - 1 - i) (range N) := fun x hx y hy e => by
  have := mem_range.mp hx; have := mem_range.mp hy
  dsimp only at e; omega

theorem seg_out (m y : ℕ) : seg (fun i => m + i) y = Ico m (m + y) := by
  ext x; simp only [seg, mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro hx; exact ⟨x - m, by omega, by omega⟩

theorem seg_out_inj (m N : ℕ) : Set.InjOn (fun i => m + i) (range N) := fun x _ y _ e => by dsimp only at e; omega

end Corner.Cube
