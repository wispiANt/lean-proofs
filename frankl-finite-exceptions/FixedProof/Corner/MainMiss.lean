module

public import FixedProof.Corner.MainDesc
public import FixedProof.Corner.MainLift

@[expose] public section

/-! Lemma 18, second part: few sets of rank `K` are missing. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ V : ℝ} {P : Dat r}

/-- the proportion of a rank from the two sections -/
theorem prop_split {s K : ℕ} {T : Finset (Finset ℕ)} (hT : T ⊆ (range (s + 1)).powerset) (h1 : 1 ≤ K) (h2 : K ≤ s) :
    prop (s + 1) T K = (1 - (K : ℝ) / (s + 1)) * prop s (minus s T) K + (K : ℝ) / (s + 1) * prop s (plus s T) (K - 1) := by
  have c1 := sum_sections hT fun j => if j = K then (1:ℝ) else 0
  rw [sum_boole, sum_boole, sum_boole] at c1
  have e1 : (plus s T).filter (fun I => I.card + 1 = K) = (plus s T).filter fun I => I.card = K - 1 := by
    ext I; simp only [mem_filter]; constructor <;> rintro ⟨h3, h4⟩ <;> exact ⟨h3, by omega⟩
  rw [e1, ← prop_card hT, ← prop_card (minus_sub s T), ← prop_card (plus_sub s T)] at c1
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at c1 ⊢
  have b0 : (0:ℝ) < (s + 1).choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have b1 : ((s + 1).choose (k + 1) : ℝ) * (k + 1) = (s + 1) * s.choose k := by
    have := Nat.add_one_mul_choose_eq s k
    exact_mod_cast this.symm
  have b2 : ((s + 1).choose (k + 1) : ℝ) = s.choose k + s.choose (k + 1) := by exact_mod_cast Nat.choose_succ_succ s k
  have s0 : (0:ℝ) < s + 1 := by positivity
  push_cast
  refine mul_left_cancel₀ b0.ne' (c1.trans ?_)
  have b3 : ((s + 1).choose (k + 1) : ℝ) * (((k:ℝ) + 1) / (s + 1)) = s.choose k := by rw [← mul_div_assoc, b1]; field_simp
  have b4 : ((s + 1).choose (k + 1) : ℝ) * (1 - ((k:ℝ) + 1) / (s + 1)) = s.choose (k + 1) := by rw [mul_sub, b3, b2]; ring
  rw [mul_add, ← mul_assoc, ← mul_assoc, b3, b4]

namespace Env
variable (E : Env δ C P)
include E

/-- the probability of a label against its frequency in the `K`-sets -/
theorem freq {x : Nd r} (hx : P.Ok x) (l : Fin r) {K : ℕ} (hK : |P.XX x l - K| ≤ 1) :
    1 ≤ K ∧ K + 1 ≤ x.m ∧ |P.pr x l - (K : ℝ) / x.m| ≤ 4 * r * P.h := by
  have hw := E.win_self hx
  have hr0 := P.r0
  have hr3 := P.r3'
  have h0 := E.N.h0
  have w0 := E.N.w0
  have t0 := P.t0
  obtain ⟨h1, h2⟩ := abs_le.mp hK
  obtain ⟨h3, h4⟩ := abs_le.mp (hx.rX l)
  have h5 := E.x_le hw
  have ett := E.ett
  have hm0 : (0:ℝ) < x.m := by exact_mod_cast hx.m1
  have k1 : (1:ℝ) ≤ K := by linarith
  have k2 : (K:ℝ) + 1 ≤ x.m := by linarith
  refine ⟨by exact_mod_cast k1, by exact_mod_cast k2, ?_⟩
  have h6 := E.pr_near hx l
  have hmw : 0.9 * P.w ≤ x.m := by
    have := (abs_le.mp hx.wm).1
    have h6 : P.et * P.w ≤ 1 / 100 * P.w := mul_le_mul_of_nonneg_right (E.N.et1.trans E.N.d1) w0.le
    linarith
  have htw : (P.t:ℝ) ≤ 1.01 * (r * P.h * P.w) := by
    have h7 := mul_le_mul_of_nonneg_left E.N.t3 hr0.le
    have h8 : r * (P.t / r : ℝ) = P.t := by field_simp
    rw [h8] at h7
    have := mul_le_mul_of_nonneg_right (show 1 + δ ≤ 1.01 by linarith [E.N.d1]) (show 0 ≤ r * (P.w * P.h) by positivity)
    linarith
  have h7 : |(K:ℝ) / x.m - 1 / r| ≤ 1.2 * (r * P.h) := by
    have hxm : P.x x.m = (x.m - P.t) / r := rfl
    have h8 : P.t / (r:ℝ) ≤ P.t / 3 := by gcongr
    have h9 : 0 < P.t / (r:ℝ) := by positivity
    have e : (K:ℝ) / x.m - 1 / r = (K - x.m / r) / x.m := by field_simp
    rw [e, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
    have h10 : P.x x.m = x.m / r - P.t / r := by rw [hxm]; ring
    have h11 : 0 < r * P.h := by positivity
    have h12 := mul_le_mul_of_nonneg_left hmw h11.le
    have h13 : P.et * P.t ≤ 1 / 100 * P.t := mul_le_mul_of_nonneg_right (E.N.et1.trans E.N.d1) t0.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨a1, a2⟩ := abs_le.mp h6; obtain ⟨a3, a4⟩ := abs_le.mp h7
  have := mul_le_mul_of_nonneg_right hr3 h0.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {y : Nd r} {K : Fin r → ℕ} {Θ ρ : ℝ} {a : ℕ}

/-- the missing proportion at the top, averaged over `n` levels -/
theorem miss (hact : ∀ {j : ℕ} {x : Nd r} {K' : Fin r → ℕ}, Desc P κ y K j x K' → j < a →
      P.Ok x ∧ 1 / 2 ≤ P.pp x ∧ (∀ l, |1 - P.ll x l| ≤ Θ) ∧ ∀ l, |P.XX x l - K' l| ≤ ρ) (hρ : ρ + Θ + C * P.chi ≤ 1 / 4) (hΘ : 0 ≤ Θ)
    (hρ0 : 0 ≤ ρ) (l : Fin r) (n : ℕ) :
    ∀ {j : ℕ} {x : Nd r} {K' : Fin r → ℕ}, Desc P κ y K j x K' → j + n ≤ a →
      n * (1 - prop x.m (x.S l) (K' l)) ≤ C * P.w * (2 * r / P.h) * P.cost κ n x +
        n * (C * (P.w * (r * (C * P.chi)) + (ρ + Θ + C * P.chi) + P.chi)) + n ^ 2 * (4 * r * P.h) := by
  have hC0 := E.C0
  have hh := E.N.h0
  have w0 := E.N.w0
  have hr0 := P.r0
  have hchi0 := E.N.chi0
  have hchi : 0 ≤ C * P.chi := mul_nonneg hC0.le hchi0.le
  induction n with
  | zero => intro j x K' _ _; simp [Dat.cost]
  | succ n ih =>
    intro j x K' h hj
    obtain ⟨hx, hp, hl, hX⟩ := hact h (by omega)
    obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
    have hs1 : x.m - 1 = s := by omega
    have hsub := hx.tm.sub l
    obtain ⟨k1, k2, k3⟩ := E.freq hx l (K := K' l) (by linarith [hX l])
    rw [hs] at hsub k2 k3
    have hspl := prop_split hsub k1 (by omega)
    -- one node
    have hz : |P.zz x l - K' l| ≤ ρ + Θ + C * P.chi := by
      have h1 := abs_sub_le (P.zz x l) (P.XX x l) (K' l)
      rw [abs_sub_comm (P.zz x l) (P.XX x l)] at h1
      linarith [E.X_z' hx l, hl l, hX l]
    obtain ⟨u1, u2⟩ := (E.K.row (E.node hx hs l).1).2.2.2.2.2 (K' l) _ (by positivity) hρ hz
    have u2 := u2 k1
    have he := E.e_of_gam hx hp l
    have g0 := (E.gam_ge hx).2.2.2
    obtain ⟨B, hB⟩ : ∃ B, B = C * (P.w * (r * (C * P.chi)) + (ρ + Θ + C * P.chi) + P.chi) := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = C * P.w * (2 * r / P.h) := ⟨_, rfl⟩
    have one : C * (P.w * |1 - P.ll x l| + (ρ + Θ + C * P.chi) + P.chi) ≤ A * P.gam x + B := by
      have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ C * P.w by positivity)
      rw [hA, hB]; linarith
    have u1' := u1.trans one
    have u2' := u2.trans one
    rw [← hB, ← hA]
    rw [← hB, ← hA] at ih
    obtain ⟨lam, hlam⟩ : ∃ q, q = (K' l : ℝ) / (s + 1) := ⟨_, rfl⟩
    push_cast at k3
    rw [← hlam] at hspl k3
    have l0 : 0 ≤ lam := by rw [hlam]; positivity
    have l1 : lam ≤ 1 := by
      rw [hlam, div_le_one (by positivity)]
      have : (K' l : ℝ) + 1 ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast k2
      push_cast at this; linarith
    obtain ⟨p, hpd⟩ : ∃ p, p = 1 - prop s (minus s (x.S l)) (K' l) := ⟨_, rfl⟩
    obtain ⟨q, hqd⟩ : ∃ q, q = 1 - prop s (plus s (x.S l)) (K' l - 1) := ⟨_, rfl⟩
    rw [← hpd] at u1'
    rw [← hqd] at u2'
    have p0 : 0 ≤ p ∧ p ≤ 1 := by rw [hpd]; exact ⟨by linarith [prop_le_one (minus_sub s (x.S l)) (K' l)], by linarith [prop_nonneg s (minus s (x.S l)) (K' l)]⟩
    have q0 : 0 ≤ q ∧ q ≤ 1 := by rw [hqd]; exact ⟨by linarith [prop_le_one (plus_sub s (x.S l)) (K' l - 1)], by linarith [prop_nonneg s (plus s (x.S l)) (K' l - 1)]⟩
    have hM : 1 - prop x.m (x.S l) (K' l) = (1 - lam) * p + lam * q := by rw [hs, hspl, hpd, hqd]; ring
    rw [hM]
    -- the first term
    have t1 : (1 - lam) * p + lam * q ≤ A * P.gam x + B := by
      have h1 := mul_le_mul_of_nonneg_left u1' (show 0 ≤ 1 - lam by linarith)
      have h2 := mul_le_mul_of_nonneg_left u2' l0
      linarith
    -- the children
    have child : ∀ i, (n:ℝ) * (if l = i then q else p) ≤ A * P.cost κ n (P.child κ x i) + n * B + n ^ 2 * (4 * r * P.h) := fun i => by
      have h1 := ih (h.succ i) (by omega)
      have e : 1 - prop (P.child κ x i).m ((P.child κ x i).S l) (if l = i then K' l - 1 else K' l) = if l = i then q else p := by
        change 1 - prop (x.m - 1) (if l = i then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) _ = _
        rw [hs1]
        split
        · rw [hqd]
        · rw [hpd]
      rw [← e]; exact h1
    have sumc : (n:ℝ) * ((1 - P.pr x l) * p + P.pr x l * q) ≤ A * ∑ i, P.pr x i * P.cost κ n (P.child κ x i) + n * B + n ^ 2 * (4 * r * P.h) := by
      have h1 := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (child i) (E.pr_nonneg hx i)
      have e1 : ∑ i, P.pr x i * (A * P.cost κ n (P.child κ x i) + n * B + n ^ 2 * (4 * r * P.h)) =
          A * ∑ i, P.pr x i * P.cost κ n (P.child κ x i) + (∑ i, P.pr x i) * (n * B + n ^ 2 * (4 * r * P.h)) := by
        rw [mul_sum, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, P.pr x i * ((n:ℝ) * (if l = i then q else p)) = n * ((∑ i, P.pr x i) * p + P.pr x l * (q - p)) := by
        have : ∀ i, P.pr x i * ((n:ℝ) * (if l = i then q else p)) = n * (P.pr x i * p) + if l = i then n * (P.pr x i * (q - p)) else 0 := fun i => by
          split <;> ring
        rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq, if_pos (mem_univ l), ← mul_sum, ← sum_mul]; ring
      rw [e1, e2, pr_sum] at h1
      linarith
    have diff : (1 - lam) * p + lam * q ≤ (1 - P.pr x l) * p + P.pr x l * q + 4 * r * P.h := by
      have h1 : (P.pr x l - lam) * (p - q) ≤ 4 * r * P.h * 1 :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul k3 (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity))
      linarith
    have h1 := mul_le_mul_of_nonneg_left diff (show (0:ℝ) ≤ n by positivity)
    rw [cost_succ hx]
    push_cast
    have h2 : 0 ≤ (n:ℝ) * (4 * r * P.h) := by positivity
    have h3 : 0 ≤ 4 * r * P.h := by positivity
    linarith

end Env
end Corner
