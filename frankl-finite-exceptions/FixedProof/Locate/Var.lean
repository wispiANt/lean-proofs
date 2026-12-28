module

public import FixedProof.Locate.Perms
public import FixedProof.LastTools.Indep

@[expose] public section

/-!
# The variance of a row

The packets are uniform on the free labels. The variance of the row score is at least `1 / (4 r²)` up to probability `C γ²`.
-/

open Finset
open scoped BigOperators

namespace Locate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- `Z = Σ_p (b(p,0) - b(p,1))²` -/
def zsum (r : ℕ) (i0 i1 : Fin r) (b : ι × Fin r → ℝ) : ℝ := ∑ p, (b (p, i0) - b (p, i1)) ^ 2

lemma sum_sq_sub {A : Type*} [Fintype A] (b : A → ℝ) :
    ∑ x, ∑ y, (b x - b y) ^ 2 = 2 * (Fintype.card A * ∑ x, b x ^ 2 - (∑ x, b x) ^ 2) := by
  have : ∀ x y, (b x - b y) ^ 2 = b x ^ 2 - 2 * (b x * b y) + b y ^ 2 := fun x y => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

private lemma cheb_num {N k γ T e R : ℝ} (hN : 8 ≤ N) (hk : 0 < k) (hNk : N = R * k) (hR : 1 ≤ R) (hT : 1 / 2 ≤ T) (hTN : T ≤ N * γ ^ 2)
    (he : e = k * (2 * N * T / (N * (N - 1)))) :
    1 / R ≤ e ∧ k * (4 * γ ^ 2 * (2 * N * T / (N * (N - 1)))) + k * (k - 1) * ((2 * N * T) ^ 2 / (N * (N - 1) * (N - 2) * (N - 3))) - e ^ 2 ≤
      (4 * γ ^ 2 * R + 16 * γ ^ 2) * e ^ 2 := by
  have h1 : 0 < N - 1 := by linarith
  have e1 : e = 2 * k * T / (N - 1) := by rw [he]; field_simp
  have e0 : 0 < e := by rw [e1]; positivity
  have lo : 1 / R ≤ e := by
    rw [e1, div_le_div_iff₀ (by linarith) h1]; nlinarith
  refine ⟨lo, ?_⟩
  have a1 : k * (4 * γ ^ 2 * (2 * N * T / (N * (N - 1)))) = 4 * γ ^ 2 * e := by rw [he]; ring
  have a2 : 4 * γ ^ 2 * e ≤ 4 * γ ^ 2 * R * e ^ 2 := by
    have : 1 ≤ R * e := by rw [div_le_iff₀ (by linarith)] at lo; linarith
    have : e ≤ R * e ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * γ ^ 2)]
  have q0 : 0 < N * (N - 1) * (N - 2) * (N - 3) := by
    have : 0 < N - 2 := by linarith
    have : 0 < N - 3 := by linarith
    positivity
  have a3 : (2 * N * T) ^ 2 / (N * (N - 1) * (N - 2) * (N - 3)) ≤ (1 + 8 / N) * (2 * N * T / (N * (N - 1))) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ q0 (by positivity)]
    have h4 : (N * (N - 1)) ^ 2 ≤ (1 + 8 / N) * (N * (N - 1) * (N - 2) * (N - 3)) := by
      have e3 : (1 + 8 / N) * (N * (N - 1) * (N - 2) * (N - 3)) = (N + 8) * ((N - 1) * ((N - 2) * (N - 3))) := by field_simp
      rw [e3]
      have : (N * (N - 1)) ^ 2 = (N - 1) * (N ^ 2 * (N - 1)) := by ring
      rw [this, show (N + 8) * ((N - 1) * ((N - 2) * (N - 3))) = (N - 1) * ((N + 8) * ((N - 2) * (N - 3))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ h1.le
      nlinarith [mul_nonneg (by linarith : 0 ≤ N) (by linarith : 0 ≤ N - 8)]
    calc _ ≤ (2 * N * T) ^ 2 * ((1 + 8 / N) * (N * (N - 1) * (N - 2) * (N - 3))) := by gcongr
      _ = _ := by ring
  have a4 : k * (k - 1) * ((2 * N * T) ^ 2 / (N * (N - 1) * (N - 2) * (N - 3))) ≤ (1 + 8 / N) * e ^ 2 := by
    calc _ ≤ k * k * ((2 * N * T) ^ 2 / (N * (N - 1) * (N - 2) * (N - 3))) := by
          refine mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ k * k * ((1 + 8 / N) * (2 * N * T / (N * (N - 1))) ^ 2) := by gcongr
      _ = _ := by rw [he]; ring
  have a5 : 8 / N ≤ 16 * γ ^ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have a6 := mul_le_mul_of_nonneg_right a5 (sq_nonneg e)
  rw [a1]; linarith

lemma desc_four {n : ℕ} (h : 4 ≤ n) : ((n.descFactorial 4 : ℕ) : ℝ) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have : (4 + m).descFactorial 4 = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    simp only [Nat.descFactorial, Nat.sub_zero, mul_one]
    rw [show 4 + m - 3 = m + 1 by omega, show 4 + m - 2 = m + 2 by omega, show 4 + m - 1 = m + 3 by omega]; ring
  rw [this]; push_cast; ring

lemma cheb {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ) {e a K : ℝ} (e0 : 0 < e) (ha : a ≤ e / 2) (h2 : 𝔼 ω, Z ω ^ 2 - e ^ 2 ≤ K * e ^ 2)
    (h1 : 𝔼 ω, Z ω = e) : 𝔼 ω, (if Z ω < a then (1 : ℝ) else 0) ≤ 4 * K := by
  have m3 : 𝔼 ω, (Z ω - e) ^ 2 ≤ K * e ^ 2 := by
    have : ∀ ω, (Z ω - e) ^ 2 = Z ω ^ 2 - 2 * e * Z ω + e ^ 2 := fun ω => by ring
    simp only [this, ex_add, ex_sub, ex_mul, h1, Fintype.expect_const]
    linarith
  have m4 : 𝔼 ω, (if Z ω < a then (1 : ℝ) else 0) ≤ 𝔼 ω, 4 / e ^ 2 * (Z ω - e) ^ 2 := ex_mono fun ω => by
    split
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    · positivity
  refine m4.trans ?_
  rw [ex_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

lemma ex_nn {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ 𝔼 ω, f ω := ex_nonneg h

set_option maxHeartbeats 600000 in
/-- the variance of the packets is bounded below up to probability `C γ²` -/
theorem zsum_small (hr : 3 ≤ r) {i0 i1 : Fin r} (h01 : i0 ≠ i1) {b : ι × Fin r → ℝ} {γ : ℝ} (hb : ∀ x, |b x| ≤ γ)
    (hN : 8 ≤ Fintype.card (ι × Fin r))
    (hT : 1 / 2 ≤ ∑ x, b x ^ 2 - (∑ x, b x) ^ 2 / Fintype.card (ι × Fin r)) :
    𝔼 σ : Equiv.Perm (ι × Fin r), (if zsum r i0 i1 (fun x => b (σ x)) < 1 / (2 * r) then (1 : ℝ) else 0) ≤ (16 * r + 64) * γ ^ 2 := by
  classical
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set T := ∑ x, b x ^ 2 - (∑ x, b x) ^ 2 / Fintype.card (ι × Fin r) with hTd
  set N : ℝ := ((Fintype.card (ι × Fin r) : ℕ) : ℝ) with hNd
  set k : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hkd
  have hN' : 8 ≤ N := by rw [hNd]; exact_mod_cast hN
  have hNk : N = r * k := by rw [hNd, hkd, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have k0 : 0 < k := by nlinarith
  have γ0 : 0 ≤ γ := by
    rcases isEmpty_or_nonempty (ι × Fin r) with h | ⟨⟨x⟩⟩
    · rw [Fintype.card_eq_zero] at hN; omega
    · exact (abs_nonneg _).trans (hb x)
  have hTN : T ≤ N * γ ^ 2 := by
    have : ∑ x, b x ^ 2 ≤ ∑ _x : ι × Fin r, γ ^ 2 := sum_le_sum fun x _ => sq_le_sq' (abs_le.1 (hb x)).1 (abs_le.1 (hb x)).2
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    have : 0 ≤ (∑ x, b x) ^ 2 / N := by positivity
    linarith
  set f : ι × Fin r → ι × Fin r → ℝ := fun x y => (b x - b y) ^ 2 with hf
  have f0 : ∀ x y, 0 ≤ f x y := fun x y => sq_nonneg _
  have f4 : ∀ x y, f x y ≤ 4 * γ ^ 2 := fun x y => by
    have h1 := abs_le.1 (hb x); have h2 := abs_le.1 (hb y)
    simp only [hf]; nlinarith [sq_nonneg (b x + b y)]
  have M : ∑ x, ∑ y, f x y = 2 * N * T := by
    simp only [hf]; rw [sum_sq_sub, ← hNd, hTd]; field_simp
  have hne : ∀ p : ι, (p, i0) ≠ (p, i1) := fun p h => h01 (congrArg Prod.snd h)
  have e2 : ∀ p : ι, 𝔼 σ : Equiv.Perm (ι × Fin r), f (σ (p, i0)) (σ (p, i1)) = 2 * N * T / (N * (N - 1)) := fun p => by
    rw [ex_two (by omega) (hne p) f (fun x => by simp [hf]), M]
  set e := k * (2 * N * T / (N * (N - 1))) with he
  obtain ⟨n1, n2⟩ := cheb_num hN' k0 hNk (by linarith) hT hTN he
  set Z : Equiv.Perm (ι × Fin r) → ℝ := fun σ => zsum r i0 i1 fun x => b (σ x) with hZ
  have Zf : ∀ σ, Z σ = ∑ p, f (σ (p, i0)) (σ (p, i1)) := fun σ => rfl
  have m1 : 𝔼 σ, Z σ = e := by
    simp only [Zf, expect_sum_comm, e2, sum_const, card_univ, nsmul_eq_mul]; rfl
  have m2 : 𝔼 σ, Z σ ^ 2 ≤ k * (4 * γ ^ 2 * (2 * N * T / (N * (N - 1)))) +
      k * (k - 1) * ((2 * N * T) ^ 2 / (N * (N - 1) * (N - 2) * (N - 3))) := by
    simp only [Zf, sq (∑ p, _), sum_mul_sum, expect_sum_comm]
    have h3 : ∀ p : ι, ∑ q, 𝔼 σ : Equiv.Perm (ι × Fin r), f (σ (p, i0)) (σ (p, i1)) * f (σ (q, i0)) (σ (q, i1)) ≤
        4 * γ ^ 2 * (2 * N * T / (N * (N - 1))) + (k - 1) * ((2 * N * T) ^ 2 / (N * (N - 1) * (N - 2) * (N - 3))) := fun p => by
      rw [← add_sum_erase _ _ (mem_univ p)]
      refine add_le_add ?_ ?_
      · rw [← e2 p, ← ex_mul]
        exact ex_mono fun σ => mul_le_mul_of_nonneg_right (f4 _ _) (f0 _ _)
      · have h5 : ∀ q ∈ univ.erase p, 𝔼 σ : Equiv.Perm (ι × Fin r), f (σ (p, i0)) (σ (p, i1)) * f (σ (q, i0)) (σ (q, i1)) ≤
            (2 * N * T) ^ 2 / (N * (N - 1) * (N - 2) * (N - 3)) := fun q hq => by
          have hpq : p ≠ q := (ne_of_mem_erase hq).symm
          have := ex_four (a := (p, i0)) (b := (p, i1)) (c := (q, i0)) (d := (q, i1)) (by
            intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]) f f0
          rw [M] at this
          rwa [desc_four (by omega)] at this
        refine (sum_le_sum h5).trans_eq ?_
        rw [sum_const, card_erase_of_mem (mem_univ p), card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨p⟩)]
        push_cast; rfl
    refine (sum_le_sum fun p _ => h3 p).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]; simp only [← hkd]; ring
  have e0 : 0 < e := lt_of_lt_of_le (by positivity) n1
  have a1 : 1 / (2 * (r : ℝ)) ≤ e / 2 := by
    have : 1 / (2 * (r : ℝ)) = 1 / r / 2 := by ring
    rw [this]; exact div_le_div_of_nonneg_right n1 (by norm_num)
  refine (cheb Z e0 a1 ((sub_le_sub_right m2 _).trans n2) m1).trans_eq ?_
  ring

end Locate
