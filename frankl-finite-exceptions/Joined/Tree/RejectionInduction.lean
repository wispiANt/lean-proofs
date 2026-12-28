module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Joined.Tree.RejectionMoments

@[expose] public section

open Finset

namespace WindowTree

/-- In the rejection induction, the bound by one below the rescaled
threshold changes a factor C to the smaller factor C^(2/p). -/
theorem rejection_induction_sum (s C B : ℝ) (p n : ℕ) (hs : 1 ≤ s) (hC : 1 ≤ C)
    (hB : 0 ≤ B) (hp : 3 ≤ p) (d : ℕ → ℝ)
    (hunit : ∀ j, 1 ≤ j → j ≤ n → d j ≤ 1)
    (htail : ∀ j, 1 ≤ j → j ≤ n → d j ≤ C * ((s / j)^p + B / j)) :
    (∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) * d (i + 1)) ≤
      8 * C^(2 / (p : ℝ)) * s^2 + C * B * n := by
  let c := C^(1 / (p : ℝ))
  let a := ⌈s*c⌉₊
  have hc : 1 ≤ c := Real.one_le_rpow hC (by positivity)
  have hsc : 1 ≤ s*c := one_le_mul_of_one_le_of_one_le hs hc
  have hsa : s * c ≤ a := Nat.le_ceil _
  have ha : 0 < a := by
    by_contra! ht
    have ht' : a = 0 := by omega
    rw [ht', Nat.cast_zero] at hsa
    linarith
  have ha' : (a : ℝ) ≤ 2 * (s*c) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ s*c by linarith)
    dsimp [a]
    linarith
  have hcPow : c^p = C := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast (show 0 ≤ C by linarith)]
    rw [div_mul_cancel₀ _ (by exact_mod_cast (show p ≠ 0 by omega)), Real.rpow_one]
  have hc2 : c^2 = C^(2 / (p : ℝ)) := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast (show 0 ≤ C by linarith)]
    norm_num
    congr 1
    ring
  have htail' (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      d j ≤ (1 : ℝ) * ((a : ℝ) / j)^p + (C*B) / j := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hbase : s*c / j ≤ (a : ℝ) / j := div_le_div_of_nonneg_right hsa hj'.le
    have hh : C * (s / j)^p = (s*c / j)^p := by
      rw [mul_comm s c, mul_div_assoc, mul_pow, hcPow]
    rw [one_mul]
    calc
      _ ≤ C * ((s / j)^p + B / j) := htail j hj hjn
      _ ≤ _ := by
        rw [mul_add, hh, ← mul_div_assoc]
        exact add_le_add_left (pow_le_pow_left₀ (by positivity) hbase _) _
  have h := weighted_rejection_moment a n 2 p ha (by decide) hp d 1 (C * B)
    (by norm_num) (by positivity) hunit htail'
  norm_num only [Nat.reduceSub, pow_one, one_add_one_eq_two] at h
  have ha2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha' 2
  rw [mul_pow, mul_pow, hc2] at ha2
  nlinarith

/-- Finite scalar induction of §26.1 after the clipped-tree and rank
comparisons have supplied the recurrence. The constants are shown
explicitly so the small window is chosen before increasing C. -/
theorem rejection_tail_induction
    (q p R : ℕ) (hq : 0 < q) (hp : 3 ≤ p)
    (s H B A γ χ C : ℝ)
    (hs : 1 ≤ s) (hH : 0 ≤ H) (hB : 1 + H*s^2 ≤ B)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hχ : 0 ≤ χ) (hC : 1 ≤ C)
    (hclose : γ * (16*q : ℝ)^p ≤ 1/4)
    (hscale : 4 * A * (16*q : ℝ)^p ≤ C)
    (hsmall : χ * H * R ≤ 1/4)
    (hsum : 32 * χ * C^(2 / (p : ℝ)) ≤ C)
    (d : ℕ → ℝ) (hunit : ∀ k, 1 ≤ k → k ≤ R → d k ≤ 1)
    (hbase : ∀ k, 1 ≤ k → k ≤ R → ((k : ℝ) < s ∨ k < 16*q) →
      d k ≤ C * ((s / k)^p + B / k))
    (hrec : ∀ k, 1 ≤ k → k ≤ R → s ≤ (k : ℝ) → 16*q ≤ k →
      let l := k / (8*q)
      let M := 4*q*l
      (k : ℝ) * d k ≤ A * (B + s * (s / l)^p) + γ * k * d l +
        χ * H * (∑ i ∈ range M, ((i+1 : ℕ) : ℝ) * d (i+1))) :
    ∀ k, 1 ≤ k → k ≤ R → d k ≤ C * ((s / k)^p + B / k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hkR
    by_cases hb : (k : ℝ) < s ∨ k < 16*q
    · exact hbase k hk hkR hb
    · push Not at hb
      obtain ⟨hks, hkq⟩ := hb
      let l := k / (8*q)
      let M := 4*q*l
      have hq8 : 0 < 8*q := by omega
      have hl : 1 ≤ l := (Nat.le_div_iff_mul_le hq8).mpr (by omega)
      have hle : l * (8*q) ≤ k := Nat.div_mul_le_self k _
      have hlt : l < k := by nlinarith
      have hM : M < k := by dsimp [M]; nlinarith
      have hkL : k ≤ 16*q*l := by
        have hmod := Nat.mod_lt k hq8
        have heq := Nat.div_add_mod k (8*q)
        change 8*q*l + k % (8*q) = k at heq
        nlinarith
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      have hnonB : 0 ≤ B := by nlinarith [mul_nonneg hH (sq_nonneg s)]
      have hupper : s / (l : ℝ) ≤ (16*q : ℝ) * (s / k) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hl' hk']
        have hh : (k : ℝ) ≤ 16*q*l := by exact_mod_cast hkL
        nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ s)]
      let Q : ℝ := (16*q : ℝ)^p
      have hQ : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast (show 1 ≤ 16*q by omega))
      have hpow : (s / l)^p ≤ Q * (s / k)^p := by
        simpa only [Q, mul_pow] using pow_le_pow_left₀ (by positivity) hupper p
      have hratio : (k : ℝ) / l ≤ Q := by
        have hh : (k : ℝ) ≤ 16*q*l := by exact_mod_cast hkL
        have hq' : (1 : ℝ) ≤ 16*q := by exact_mod_cast (show 1 ≤ 16*q by omega)
        exact ((div_le_iff₀ hl').mpr hh).trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hq' (show 1 ≤ p by omega))
      have hAquarter : A * Q ≤ C / 4 := by dsimp [Q]; linarith
      have hγquarter : γ * Q ≤ 1/4 := hclose
      let D := C * ((k : ℝ) * (s / k)^p + B)
      have h1 : A * (B + s * (s / l)^p) ≤ D / 4 := by
        have ht := mul_le_mul hks hpow (by positivity) (by positivity : 0 ≤ (k : ℝ))
        have hAB := mul_le_mul_of_nonneg_left hQ hA
        have hcomp := mul_le_mul_of_nonneg_right hAquarter
          (show 0 ≤ (k : ℝ) * (s / k)^p + B by positivity)
        dsimp [D]
        nlinarith [mul_le_mul_of_nonneg_left ht hA, mul_le_mul_of_nonneg_right hAB hnonB]
      have h2 : γ * k * d l ≤ D / 4 := by
        have hdl := ih l hlt hl (hlt.le.trans hkR)
        have hh := mul_le_mul_of_nonneg_left hdl (show 0 ≤ γ * (k : ℝ) by positivity)
        have hd₁ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ γ * (k : ℝ) * C by positivity)
        have hd₂ := mul_le_mul_of_nonneg_right hratio (show 0 ≤ γ * C * B by positivity)
        have hd₃ := mul_le_mul_of_nonneg_right hγquarter
          (show 0 ≤ C * ((k : ℝ) * (s / k)^p + B) by positivity)
        calc
          _ ≤ _ := hh
          _ = (γ * k * C) * (s/l)^p + ((k : ℝ)/l) * (γ*C*B) := by ring
          _ ≤ (γ * k * C) * (Q * (s/k)^p) + Q * (γ*C*B) := add_le_add hd₁ hd₂
          _ = γ * Q * D := by dsimp [D]; ring
          _ ≤ _ := by convert hd₃ using 1; ring
      have hmom := rejection_induction_sum s C B p M hs hC hnonB hp d
        (fun j hj hjM => hunit j hj (hjM.trans (hM.le.trans hkR)))
        (fun j hj hjM => ih j (hjM.trans_lt hM) hj (hjM.trans (hM.le.trans hkR)))
      have h3 : χ * H * (∑ i ∈ range M, ((i+1 : ℕ) : ℝ) * d (i+1)) ≤ C * B / 2 := by
        have hHM := mul_le_mul_of_nonneg_left
          (show (M : ℝ) ≤ R by exact_mod_cast hM.le.trans hkR) (show 0 ≤ χ*H by positivity)
        have hC₁ := mul_le_mul_of_nonneg_right (show 8 * χ * C^(2 / (p : ℝ)) ≤ C/4 by linarith)
          (show 0 ≤ H*s^2 by positivity)
        have hC₂ := mul_le_mul_of_nonneg_right (hHM.trans hsmall) (show 0 ≤ C*B by positivity)
        have hC₃ := mul_le_mul_of_nonneg_left (show H*s^2 ≤ B by linarith) (show 0 ≤ C/4 by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hmom (show 0 ≤ χ*H by positivity)]
      have h := hrec k hk hkR hks hkq
      change (k : ℝ)*d k ≤ _ at h
      have hD : C * B ≤ D := by dsimp [D]; nlinarith [show 0 ≤ C * (k : ℝ) * (s / k)^p by positivity]
      have res : (k : ℝ) * d k ≤ D := by linarith
      apply (le_of_mul_le_mul_left ?_ hk')
      dsimp [D] at res
      convert res using 1
      field_simp

/-- Uniform constants for the scalar recurrence. At small ranks the
trivial bound by one supplies the induction base. -/
theorem rejection_tail_induction_uniform
    (q p : ℕ) (hq : 0 < q) (hp : 3 ≤ p) (A γ χ : ℝ)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hχ : 0 ≤ χ)
    (hclose : γ * (16*q : ℝ)^p ≤ 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℕ) (s H : ℝ) (d : ℕ → ℝ),
      1 ≤ s → 0 ≤ H → χ * H * R ≤ 1/4 →
      (∀ k, 1 ≤ k → k ≤ R → d k ≤ 1) →
      (∀ k, 1 ≤ k → k ≤ R → s ≤ (k : ℝ) → 16*q ≤ k →
        let l := k / (8*q)
        let M := 4*q*l
        let B := 1 + H*s^2
        (k : ℝ) * d k ≤ A * (B + s * (s / l)^p) + γ * k * d l +
          χ * H * (∑ i ∈ range M, ((i+1 : ℕ) : ℝ) * d (i+1))) →
      ∀ k, 1 ≤ k → k ≤ R → d k ≤ C * ((s / k)^p + (1 + H*s^2) / k) := by
  let v : ℝ := max 1 (32*χ)
  let Q : ℝ := (16*q : ℝ)^p
  let C : ℝ := max (v^3) (max Q (4*A*Q))
  have hv : 1 ≤ v := le_max_left _ _
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ 16*q := by exact_mod_cast (show 1 ≤ 16*q by omega)
  have hQ : 1 ≤ Q := one_le_pow₀ hq'
  have hQC : Q ≤ C := (le_max_left Q _).trans (le_max_right _ _)
  have hC := hQ.trans hQC
  have hCp : (0 : ℝ) < C := by linarith
  have hvC : v^3 ≤ C := le_max_left _ _
  have hfloor : 32 * χ ≤ C^(1/3 : ℝ) := calc
    _ ≤ v := le_max_right _ _
    _ = (v^3)^(1/3 : ℝ) := by
      rw [← Real.rpow_natCast_mul (show 0 ≤ v by linarith)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hvC (by norm_num)
  have hexp : (2 : ℝ) / p ≤ 2/3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp'
  have hsub : 32 * χ * C^(2 / (p : ℝ)) ≤ C := calc
    _ ≤ C^(1/3 : ℝ) * C^(2/3 : ℝ) := mul_le_mul hfloor
      (Real.rpow_le_rpow_of_exponent_le hC hexp) (by positivity) (by positivity)
    _ = C := by rw [← Real.rpow_add hCp]; norm_num
  refine ⟨C, hC, ?_⟩
  intro R s H d hs hH hsmall hunit hrec
  have hscale : 4*A*(16*q : ℝ)^p ≤ C := (le_max_right Q _).trans (le_max_right _ _)
  apply rejection_tail_induction q p R hq hp s H (1 + H*s^2) A γ χ C hs hH le_rfl
    hA hγ hχ hC hclose hscale hsmall hsub d hunit ?_ hrec
  intro k hk hkR hcase
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hB : 0 ≤ 1 + H * s^2 := by positivity
  refine (hunit k hk hkR).trans ?_
  rcases hcase with h | h
  · have hs' : (1 : ℝ) ≤ s/k := (le_div_iff₀ hk').mpr (by linarith)
    have hpow : (1 : ℝ) ≤ (s/k)^p := one_le_pow₀ hs'
    exact one_le_mul_of_one_le_of_one_le hC (hpow.trans (le_add_of_nonneg_right (by positivity)))
  · have hkq : (k : ℝ) ≤ 16*q := by exact_mod_cast h.le
    have hh : (1 : ℝ) / (16*q) ≤ s/k := by
      rw [div_le_div_iff₀ (by positivity : 0 < (16 : ℝ)*q) hk']
      nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (16 : ℝ)*q by positivity)]
    have hpw := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ)/(16*q) by positivity) hh p
    rw [div_pow, one_pow] at hpw
    have hone : (1 : ℝ) ≤ Q * (s/k)^p := by
      rw [mul_comm]
      exact (div_le_iff₀ (show 0 < Q by linarith)).mp hpw
    calc
      _ ≤ _ := hone
      _ ≤ C * (s/k)^p := mul_le_mul_of_nonneg_right hQC (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (div_nonneg hB hk'.le)) (by linarith)

end WindowTree
