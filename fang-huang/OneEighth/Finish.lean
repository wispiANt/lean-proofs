module
public import OneEighth.Certificates

@[expose] public section
/-! The comparison for every dimension `n ≥ 6`. -/
namespace FangHuang
open Finset

/-! ### Real arithmetic for the four alternatives

`A`, `M`, `Z` stand for `C(N-a)`, `2SN` and `Cz` with `a = |N-2m|`. -/
section
variable {n A M Z β b w v p τ : ℝ}

private theorem finish_one (hn : 0 < n) (hA : 0 ≤ A) (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hβ : 0 ≤ β)
    (hb : b * n ≤ β * w) (hv : 0 ≤ v) (t1 : τ ≤ 1)
    (c : 10*n*Z + 5*n*A + 26*A*β ≤ 4*n*(A+M)) (h : w ≤ 13/5) :
    A*(τ/2+b) - A*(3-w) + Z*(1-v) - M*(3-w) ≤ 0 := by
  have h1 : A*(b*n) ≤ A*(β*(13/5)) :=
    mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left h hβ)) hA
  have h2 : 0 ≤ (n*(A+M))*(13/5-w) := mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ (n*A)*(1-τ) := mul_nonneg (by positivity) (by linarith)
  have h4 : 0 ≤ n*Z*v := by positivity
  refine le_of_mul_le_mul_left ?_ hn
  linarith

private theorem finish_two (hn : 0 < n) (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hβ : 0 ≤ β)
    (hb : b * n ≤ β * w) (hv : 0 ≤ v)
    (c : 25*n*Z + 73*A*β ≤ 2*n*(A+M)) (hAM : A ≤ M)
    (h : w ≤ 73/25 ∧ w + τ/2 ≤ 3 ∧ 2*w + τ/2 ≤ 146/25) :
    A*(τ/2+b) - A*(3-w) + Z*(1-v) - M*(3-w) ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have k1 : A*(b*n) ≤ A*(β*(73/25)) :=
    mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left h1 hβ)) hA
  have k2 : 0 ≤ (n*(M-A))*(73/25-w) :=
    mul_nonneg (mul_nonneg hn.le (by linarith)) (by linarith)
  have k3 : 0 ≤ (n*A)*(146/25-2*w-τ/2) := mul_nonneg (by positivity) (by linarith)
  have k4 : 0 ≤ n*Z*v := by positivity
  refine le_of_mul_le_mul_left ?_ hn
  linarith

private theorem finish_three (hn : 3 < n) (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hβ : 0 ≤ β)
    (hb : b ≤ β * p)
    (c : 88*(n-3)*Z + 88*A*β ≤ 25*(n-3)*(M-Z))
    (h : w ≤ 47/16 ∧ w + τ/2 ≤ 3 ∧ p * (n-3) ≤ 11/50 ∧ 1 - v ≤ 11/50 + (3-w)) :
    A*(τ/2+b) - A*(3-w) + Z*(1-v) - M*(3-w) ≤ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have n3 : 0 < n - 3 := by linarith
  have k1 : A*(b*(n-3)) ≤ A*(β*(11/50)) := by
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc b*(n-3) ≤ β*p*(n-3) := mul_le_mul_of_nonneg_right hb n3.le
      _ = β*(p*(n-3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hβ
  have k2 : 0 ≤ ((n-3)*A)*(3-w-τ/2) := mul_nonneg (by positivity) (by linarith)
  have k3 : ((n-3)*Z)*(1-v) ≤ ((n-3)*Z)*(11/50+(3-w)) := by gcongr
  have k0 : 0 ≤ (n-3)*(M-Z) := by
    have : 0 ≤ 88*(n-3)*Z + 88*A*β := by positivity
    linarith
  have k4 : 0 ≤ ((n-3)*(M-Z))*(47/16-w) := mul_nonneg k0 (by linarith)
  refine le_of_mul_le_mul_left ?_ n3
  linarith

private theorem finish_four (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hβ : 0 ≤ β) (hb : b ≤ β * p) (t0 : 0 ≤ τ)
    (c : 60*Z + 3*A*β ≤ 10*M)
    (h : w + τ/2 ≤ 3 ∧ 1 - v ≤ 6 * (3-w) ∧ p ≤ 3/10 * (3-w)) :
    A*(τ/2+b) - A*(3-w) + Z*(1-v) - M*(3-w) ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have k1 : A*b ≤ A*(β*(3/10*(3-w))) :=
    mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left h3 hβ)) hA
  have k2 : 0 ≤ A*(3-w-τ/2) := mul_nonneg hA (by linarith)
  have k3 : Z*(1-v) ≤ Z*(6*(3-w)) := by gcongr
  have k4 : 0 ≤ (10*M-60*Z-3*A*β)*(3-w) := mul_nonneg (by linarith) (by linarith)
  linarith
end

/-! ### Integer criteria -/

def sumC (N m : ℕ) : ℤ := ∑ i ∈ range m, (N.choose i : ℤ)
def cA (N m : ℕ) : ℤ := N.choose m * (N - |(N:ℤ) - 2*m|)
def cM (N m : ℕ) : ℤ := 2 * sumC N m * N
def cZ (N m : ℕ) : ℤ := N.choose m * (|(N:ℤ) - 2*m| - (N - 2*m))
def cB (N m : ℕ) : ℤ := if Odd N ∧ Even m then 1 else 0

def critOne (N m : ℕ) : Prop :=
  10*(N+2)*cZ N m + 5*(N+2)*cA N m + 26*cA N m*cB N m ≤ 4*(N+2)*(cA N m + cM N m)
def critTwo (N m : ℕ) : Prop :=
  25*(N+2)*cZ N m + 73*cA N m*cB N m ≤ 2*(N+2)*(cA N m + cM N m) ∧ cA N m ≤ cM N m
def critThree (N m : ℕ) : Prop :=
  88*(N-1)*cZ N m + 88*cA N m*cB N m ≤ 25*(N-1)*(cM N m - cZ N m)
def critFour (N m : ℕ) : Prop := 60*cZ N m + 3*cA N m*cB N m ≤ 10*cM N m

instance (N m) : Decidable (critOne N m) := by unfold critOne; infer_instance
instance (N m) : Decidable (critTwo N m) := by unfold critTwo; infer_instance
instance (N m) : Decidable (critThree N m) := by unfold critThree; infer_instance
instance (N m) : Decidable (critFour N m) := by unfold critFour; infer_instance

/-- The pairs left to certificates. -/
def special : List (ℕ × ℕ) :=
  [(4,3),(5,2),(5,3),(5,4),(6,4),(7,2),(7,4),(7,5),(9,2),(9,6),(11,2),(13,2),(15,2)]

theorem small_crit : ∀ N ∈ Icc 4 20, ∀ m ∈ Icc 2 N, critOne N m ∧ critThree N m ∧
    (critFour N m ∨ (N,m) = (4,3)) ∧ (critTwo N m ∨ (N,m) ∈ special) := by
  decide +kernel

/-! ### Large dimensions -/

theorem choose_step (N j : ℕ) (h : N ≤ 2*j+1) : N.choose (j+1) ≤ N.choose j := by
  have h1 := Nat.choose_succ_right_eq N j
  have : N.choose (j+1) * (j+1) ≤ N.choose j * (j+1) := by
    rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right this (by omega)

theorem choose_anti (N i j : ℕ) (h : N ≤ 2*i+1) (hij : i ≤ j) : N.choose j ≤ N.choose i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (choose_step N j (by omega)).trans ih

theorem sumC_upper (N m : ℕ) (hm : m ≤ N) (h : N ≤ 2*m) :
    ((2*m - N : ℕ) : ℤ) * N.choose m ≤ sumC N m := by
  unfold sumC
  calc ((2*m - N : ℕ) : ℤ) * N.choose m = ∑ _i ∈ Ico (N-m) m, (N.choose m : ℤ) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; congr 2; omega
    _ ≤ ∑ i ∈ Ico (N-m) m, (N.choose i : ℤ) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h1, h2⟩ := mem_Ico.mp hi
        rcases le_total N (2*i+1) with h3 | h3
        · exact_mod_cast choose_anti N i m h3 h2.le
        · rw [← Nat.choose_symm (show i ≤ N by omega)]
          exact_mod_cast choose_anti N (N-i) m (by omega) (by omega)
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro i hi; exact mem_range.mpr (mem_Ico.mp hi).2

theorem sumC_lower (N m : ℕ) (hm : 1 ≤ m) : (m : ℤ) * N.choose m ≤ sumC N m * N := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  have h1 : (N.choose k : ℤ) ≤ sumC N (k+1) := by
    unfold sumC
    exact single_le_sum (f := fun i => (N.choose i : ℤ)) (fun _ _ => by positivity) (self_mem_range_succ k)
  have h2 : N.choose (k+1) * (k+1) ≤ N.choose k * N := by
    rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have h2' : (N.choose (k+1) : ℤ) * (k+1) ≤ N.choose k * N := by exact_mod_cast h2
  push_cast
  nlinarith

theorem large_crit (N m : ℕ) (hN : 21 ≤ N) (h1 : 1 ≤ m) (hm : m ≤ N) :
    critOne N m ∧ critTwo N m ∧ critThree N m ∧ critFour N m := by
  have hB : cB N m = 0 ∨ cB N m = 1 := by unfold cB; split <;> simp
  have hB0 : 0 ≤ cB N m := by omega
  have hB1 : cB N m ≤ 1 := by omega
  have hN' : (21 : ℤ) ≤ N := by exact_mod_cast hN
  set C : ℤ := (N.choose m : ℤ) with hC
  have hC0 : 0 ≤ C := by positivity
  unfold critOne critTwo critThree critFour
  rcases le_total (2*m) N with h | h
  · have hz : cZ N m = 0 := by
      unfold cZ; rw [abs_of_nonneg (by omega)]; ring
    have ha : cA N m = 2 * (m * C) := by
      unfold cA; rw [abs_of_nonneg (by omega)]; ring
    have hM : cA N m ≤ cM N m := by
      have := sumC_lower N m h1
      rw [ha]; unfold cM; linarith
    have hA : 0 ≤ cA N m := by rw [ha]; positivity
    have hAB : cA N m * cB N m ≤ cA N m := by nlinarith
    have hNA : 21 * cA N m ≤ N * cA N m := by nlinarith
    have hNM : N * cA N m ≤ N * cM N m := by nlinarith
    have h20 : 21 * cM N m ≤ N * cM N m := by nlinarith
    rw [hz]
    refine ⟨?_, ⟨?_, hM⟩, ?_, ?_⟩ <;> linarith
  · obtain ⟨k, hk⟩ : ∃ k, 2*m = N + k := ⟨2*m-N, by omega⟩
    have hk' : (2 : ℤ)*m = N + k := by exact_mod_cast hk
    have hkN : (k : ℤ) ≤ N := by omega
    have hk0 : (0 : ℤ) ≤ k := by positivity
    have hz : cZ N m = 2 * (k * C) := by
      unfold cZ; rw [hk', abs_of_nonpos (by omega)]; ring
    have ha : cA N m = N * C - k * C := by
      unfold cA; rw [hk', abs_of_nonpos (by omega)]; ring
    have hM : 2 * (N * (k * C)) ≤ cM N m := by
      have := sumC_upper N m hm h
      rw [show 2*m - N = k by omega] at this
      unfold cM; nlinarith
    have hM0 : cA N m ≤ cM N m := by
      have := sumC_lower N m h1
      have e : 2 * (m * C) = N * C + k * C := by linear_combination C * hk'
      have : 0 ≤ k * C := by positivity
      rw [ha]; unfold cM; linarith
    have hkC : 0 ≤ k * C := by positivity
    have hA : 0 ≤ cA N m := by rw [ha]; nlinarith
    have hAB : cA N m * cB N m ≤ cA N m := by nlinarith
    have hNA : 21 * cA N m ≤ N * cA N m := by nlinarith
    have hNk : 21 * (k * C) ≤ N * (k * C) := by nlinarith
    have hNM : N * (2 * (N * (k * C))) ≤ N * cM N m := by nlinarith
    have hNM0 : N * cA N m ≤ N * cM N m := by nlinarith
    have hNN : 21 * (N * (k * C)) ≤ N * (N * (k * C)) := by nlinarith
    have h20 : 21 * cM N m ≤ N * cM N m := by nlinarith
    rw [hz]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have : (k : ℤ) * C = 0 := by rw [h0]; simp
      rw [this]
      refine ⟨?_, ⟨?_, hM0⟩, ?_, ?_⟩ <;> linarith
    · have hNC : N * C ≤ N * (k * C) := by
        have : (1 : ℤ) ≤ k := by exact_mod_cast h0
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
      refine ⟨?_, ⟨?_, hM0⟩, ?_, ?_⟩ <;> linarith

/-! ### The comparison -/

theorem level_comparison (n t : ℕ) (hn : 6 ≤ n) (ht : 3 ≤ t) (htn : t ≤ n) :
    Certified n t (fun n w v p τ =>
      AltOne n w v p τ ∨ AltTwo n w v p τ ∨ AltThree n w v p τ ∨ AltFour n w v p τ) := by
  intro w hw h0 tot τ hτ ρ top t1 H
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m+1 := ⟨t-1, by omega⟩
  have w13 : w 1 ≤ 3 := by
    rcases H with h | h | h | h
    · exact le_trans h (by norm_num)
    · exact h.1.trans (by norm_num)
    · exact h.1.trans (by norm_num)
    · linarith [h.1, t1.1]
  by_cases hmN : m = N+1
  · -- the linear cost
    subst hmN
    have z (i : ℕ) (hi : i ≤ N) : lam (N+2) (N+1+1) (i+2) = 0 := by
      rw [lam_two_add N (N+1) i hi, kr_vanish _ _ _ (by omega)]
    have l1 : (0 : ℝ) ≤ lam (N+2) (N+1+1) 1 := by
      rw [lam_one]; push_cast; positivity
    have e : ∑ j ∈ range (N+2+1), (lam (N+2) (N+1+1) j : ℝ) * w j =
        lam (N+2) (N+1+1) 0 + lam (N+2) (N+1+1) 1 * w 1 := by
      rw [sum_range_succ', sum_range_succ', sum_eq_zero, h0]
      · ring
      · intro i hi
        rw [z i (by have := mem_range.mp hi; omega)]; simp
    rw [e, show 2 = 0+2 by rfl, z 0 (by omega), show 3 = 1+2 by rfl, z 1 (by omega)]
    push_cast
    nlinarith
  have hmN : m ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by have : 0 < N := by omega
                               exact_mod_cast this
  -- reduction to the four criteria
  let q : ℝ := (N - 2*m)/N
  have hq : q * N = N - 2*m := div_mul_cancel₀ _ hN0.ne'
  let b : ℝ := if Odd N ∧ Even m then w (N+2) else 0
  have ex := excess N m (by omega) hmN w hw h0 tot τ hτ |q| q b hq rfl rfl
  have hyN : |q| * N = |(N:ℝ) - 2*m| := by rw [← hq, abs_mul, abs_of_pos hN0]
  have eA : (cA N m : ℝ) = N * (N.choose m * (1 - |q|)) := by
    unfold cA; push_cast; rw [← hyN]; ring
  have eZ : (cZ N m : ℝ) = N * (N.choose m * (|q| - q)) := by
    unfold cZ; push_cast; rw [← hyN, ← hq]; ring
  have eM : (cM N m : ℝ) = N * (2 * ∑ i ∈ range m, (N.choose i : ℝ)) := by
    unfold cM sumC; push_cast; ring
  have key : (cA N m : ℝ)*(τ/2+b) - cA N m*(3-w 1) + cZ N m*(1-w 3) - cM N m*(3-w 1) ≤ 0 →
      ∑ j ∈ range (N+2+1), (lam (N+2) (m+1) j : ℝ) * w j ≤
      lam (N+2) (m+1) 0 + 3 * lam (N+2) (m+1) 1 + 3 * lam (N+2) (m+1) 2 + lam (N+2) (m+1) 3 := by
    intro h
    have : N * (N.choose m * ((1-|q|) * (τ/2 + b) - (1-|q|) * (3 - w 1) + (|q|-q) * (1 - w 3)) -
        2 * (∑ i ∈ range m, (N.choose i : ℝ)) * (3 - w 1)) ≤ (N:ℝ) * 0 := by
      rw [eA, eZ, eM] at h; linarith
    have := le_of_mul_le_mul_left this hN0
    linarith
  have hA : (0:ℝ) ≤ cA N m := by
    have : 0 ≤ cA N m := by
      unfold cA
      refine mul_nonneg (by positivity) ?_
      rw [sub_nonneg, abs_le]; constructor <;> omega
    exact_mod_cast this
  have hZ : (0:ℝ) ≤ cZ N m := by
    have : 0 ≤ cZ N m := mul_nonneg (by positivity) (sub_nonneg.mpr (le_abs_self _))
    exact_mod_cast this
  have hM : (0:ℝ) ≤ cM N m := by
    rw [eM]; positivity
  have hβ : (0:ℝ) ≤ cB N m := by unfold cB; split <;> simp
  have hb : b = cB N m * w (N+2) := by simp only [b, cB]; split <;> simp
  have hbn : b * ((N:ℝ)+2) ≤ cB N m * w 1 := by
    rw [hb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    push_cast at top; exact top
  have crit : critOne N m ∧ critThree N m ∧ (critFour N m ∨ (N,m) = (4,3)) ∧
      (critTwo N m ∨ (N,m) ∈ special) := by
    rcases le_total N 20 with h | h
    · exact small_crit N (mem_Icc.mpr ⟨by omega, h⟩) m (mem_Icc.mpr ⟨by omega, hmN⟩)
    · rcases h.eq_or_lt with h | h
      · exact small_crit N (mem_Icc.mpr ⟨by omega, h.symm.le⟩) m (mem_Icc.mpr ⟨by omega, hmN⟩)
      · obtain ⟨a, b, c, d⟩ := large_crit N m (by omega) (by omega) hmN
        exact ⟨a, c, Or.inl d, Or.inl b⟩
  obtain ⟨c1, c3, c4, c2⟩ := crit
  have n2 : ((N+2:ℕ):ℝ) = (N:ℝ)+2 := by push_cast; ring
  rcases H with H | H | H | H
  · refine key (finish_one (n := (N:ℝ)+2) (by linarith) hA hM hZ hβ hbn (hw 3) t1.2 ?_ H)
    unfold critOne at c1; exact_mod_cast c1
  · rcases c2 with c2 | c2
    · unfold critTwo at c2
      exact key (finish_two (n := (N:ℝ)+2) (by linarith) hA hZ hβ hbn (hw 3)
        (by exact_mod_cast c2.1) (by exact_mod_cast c2.2) H)
    · simp only [special, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at c2
      rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cert_6_4 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_7_3 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_7_4 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_7_5 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_8_5 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_9_3 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_9_5 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_9_6 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_11_3 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_11_7 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_13_3 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_15_3 w hw h0 tot τ hτ ρ top t1 H
      · exact cert_17_3 w hw h0 tot τ hτ ρ top t1 H
  · unfold critThree at c3
    refine key (finish_three (n := (N:ℝ)+2) (by have : (4:ℝ) ≤ N := by
                                                  exact_mod_cast (show 4 ≤ N by omega)
                                                linarith) hA hZ hβ hb.le ?_
      (by unfold AltThree at H; rwa [n2] at H))
    have : (88*((N:ℝ)-1)*cZ N m + 88*cA N m*cB N m) ≤ 25*((N:ℝ)-1)*(cM N m - cZ N m) := by
      exact_mod_cast c3
    linarith
  · rcases c4 with c4 | c4
    · unfold critFour at c4
      exact key (finish_four hA hZ hβ hb.le t1.1 (by exact_mod_cast c4) H)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp c4
      exact cert_6_4_four w hw h0 tot τ hτ ρ top t1 H

end FangHuang
