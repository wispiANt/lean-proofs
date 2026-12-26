module

public import FranklWangUniform.Reduction

@[expose] public section

namespace FranklWangUniform

/-- The polynomial whose sign decides the binomial comparison, expressed using the complementary rank. -/
def comparisonP (d k : ℕ) : ℤ :=
  2 * ((k : ℤ) - 2)^2 - (3 * (d : ℤ) - 1) * ((k : ℤ) - 2) -
    ((d : ℤ) - 1) * ((d : ℤ) - 2)

private theorem choose_three_pascal (b r : ℕ) :
    (b + 3).choose (r + 2) =
      b.choose (r + 2) + 3 * b.choose (r + 1) + 3 * b.choose r +
        (if 1 ≤ r then b.choose (r - 1) else 0) := by
  cases r with
  | zero =>
    simp only [Nat.zero_add, show ¬1 ≤ 0 by decide, ite_false, Nat.add_zero]
    rw [show b + 3 = b + 2 + 1 by omega, Nat.choose_succ_succ',
      Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ',
      Nat.choose_succ_succ', Nat.choose_succ_succ']
    norm_num [Nat.choose_zero_right]
    omega
  | succ r =>
    have h : 1 ≤ r + 1 := by omega
    rw [ite_eq_left h, Nat.add_sub_cancel]
    rw [show b + 3 = b + 2 + 1 by omega, Nat.choose_succ_succ',
      Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ',
      Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ']
    rw [show r + 1 + 2 = r + 2 + 1 by omega, show r + 1 + 1 = r + 2 by omega]
    omega

/-- Exact signed identity for the binomial comparison, including `k = 4`. -/
theorem comparison_identity {n k : ℕ} (hk : 4 ≤ k) (hd : 2 ≤ n - k) :
    ((n - 5).choose (k - 4) : ℤ) * comparisonP (n - k) k =
      ((k : ℤ) - 2) * ((k : ℤ) - 3) *
        ((fourOfFiveSize n k : ℤ) - starSize n k) := by
  let b := n - 5
  let r := k - 4
  let d := n - k
  have hd2 : 2 ≤ d := hd
  have hnr : n = b + 5 := by dsimp [b]; omega
  have hkr : k = r + 4 := by dsimp [r]; omega
  have hnk : b = d - 1 + r := by dsimp [b, d, r]; omega
  have h3 := choose_three_pascal b r
  have hstar : starSize n k = (b + 3).choose (r + 2) := by
    unfold starSize
    congr 1 <;> dsimp [b, r] <;> omega
  have hmodel : fourOfFiveSize n k =
      5 * b.choose r + (if 1 ≤ r then b.choose (r - 1) else 0) := by
    unfold fourOfFiveSize
    have he : k - 5 = r - 1 := by dsimp [r]; omega
    have hi : 5 ≤ k ↔ 1 ≤ r := by omega
    simp only [b, r, hi, he]
  have hdiff :
      (fourOfFiveSize n k : ℤ) - starSize n k =
        2 * (b.choose r : ℤ) - 3 * (b.choose (r + 1) : ℤ) - (b.choose (r + 2) : ℤ) := by
    rw [hmodel, hstar, h3]
    push_cast
    ring
  have h₁ := Nat.choose_succ_right_eq b r
  have h₂ := Nat.choose_succ_right_eq b (r + 1)
  have hb₁ : ((b - r : ℕ) : ℤ) = (d : ℤ) - 1 := by
    rw [hnk, Nat.add_sub_cancel]
    exact Nat.cast_sub (by omega)
  have hb₂ : ((b - (r + 1) : ℕ) : ℤ) = (d : ℤ) - 2 := by
    have he : b - (r + 1) = d - 2 := by omega
    rw [he, Nat.cast_sub hd2]
    rfl
  have e₁ := congrArg (fun x : ℕ => (x : ℤ)) h₁
  have e₂ := congrArg (fun x : ℕ => (x : ℤ)) h₂
  push_cast at e₁ e₂
  rw [hb₁] at e₁
  rw [hb₂] at e₂
  have e₃ : (b.choose (r + 2) : ℤ) * ((r : ℤ) + 2) =
      (b.choose (r + 1) : ℤ) * (d - 2 : ℤ) := by simpa [add_assoc] using e₂
  have hcast : (k : ℤ) = (r : ℤ) + 4 := by exact_mod_cast hkr
  change (b.choose r : ℤ) * comparisonP d k = _
  rw [hdiff, comparisonP, hcast]
  linear_combination (3 * ((r : ℤ) + 2) + (d - 2 : ℤ)) * e₁ + ((r : ℤ) + 1) * e₃

theorem comparison_sign {n k : ℕ} (hk : 4 ≤ k) (hd : 2 ≤ n - k) :
    (fourOfFiveSize n k ≤ starSize n k ↔ comparisonP (n - k) k ≤ 0) ∧
    (fourOfFiveSize n k = starSize n k ↔ comparisonP (n - k) k = 0) := by
  have hc : (0 : ℤ) < (n - 5).choose (k - 4) := by
    exact_mod_cast Nat.choose_pos (show k - 4 ≤ n - 5 by omega)
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hp : 0 < ((k : ℤ) - 2) * ((k : ℤ) - 3) :=
    mul_pos (by linarith) (by linarith)
  have he := comparison_identity hk hd
  let w : ℤ := (n - 5).choose (k - 4)
  let D : ℤ := ((k : ℤ) - 2) * ((k : ℤ) - 3)
  let x : ℤ := (fourOfFiveSize n k : ℤ) - starSize n k
  let z := comparisonP (n - k) k
  have heq : w * z = D * x := he
  have hw : 0 < w := hc
  have hD : 0 < D := hp
  constructor
  · have hs : x ≤ 0 ↔ z ≤ 0 := by
      calc
        x ≤ 0 ↔ D * x ≤ 0 := by simpa using (mul_le_mul_iff_right₀ hD : D * x ≤ D * 0 ↔ x ≤ 0).symm
        _ ↔ w * z ≤ 0 := by rw [heq]
        _ ↔ z ≤ 0 := by simpa using (mul_le_mul_iff_right₀ hw : w * z ≤ w * 0 ↔ z ≤ 0)
    simpa only [x, z, sub_nonpos, Nat.cast_le] using hs
  · have hz : x = 0 ↔ z = 0 := by
      calc
        x = 0 ↔ D * x = 0 := (mul_eq_zero_iff_left hD.ne').symm
        _ ↔ w * z = 0 := by rw [heq]
        _ ↔ z = 0 := mul_eq_zero_iff_left hw.ne'
    simpa only [x, z, sub_eq_zero, Nat.cast_inj] using hz


open Finset

private def Ptail (d l : ℕ) : ℤ :=
  -2 * (d : ℤ)^2 + d * (l : ℤ) + 2 * (l : ℤ)^2 + 3 * d - 3 * l - 1

private theorem comparisonP_eq_tail {d k l : ℕ} (hk : k = d + l + 1) :
    comparisonP d k = Ptail d l := by
  subst k
  unfold comparisonP Ptail
  push_cast
  ring

private theorem k_le_two_d {d k : ℕ} (hd : 2 ≤ d) (hp : comparisonP d k ≤ 0) :
    k ≤ 2 * d := by
  by_contra! h
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hk' : (2 : ℤ) * d + 1 ≤ k := by exact_mod_cast (show 2 * d + 1 ≤ k by omega)
  have hmul := mul_nonneg (show 0 ≤ (k : ℤ) - (2 * d + 1) by linarith)
    (show 0 ≤ 2 * ((k : ℤ) + 2 * d + 1 - 4) - (3 * d - 1) by linarith)
  have hpos := mul_pos (show 0 < (d : ℤ) - 1 by linarith) (show 0 < (d : ℤ) + 1 by linarith)
  unfold comparisonP at hp
  nlinarith only [hp, hmul, hpos]

private theorem floor_point (d : ℕ) (hd : 2 ≤ d) :
    let e := (7 * d - 2) / 9
    1 ≤ e ∧ e < d ∧ 7 * d ≤ 9 * e + 10 ∧ Ptail d e ≤ 0 := by
  dsimp only
  set e := (7 * d - 2) / 9
  have he₁ : 9 * e ≤ 7 * d - 2 := by omega
  have he₂ : 7 * d ≤ 9 * e + 10 := by omega
  refine ⟨by omega, by omega, he₂, ?_⟩
  by_cases h2 : d = 2
  · subst d
    decide
  have hd' : (3 : ℤ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have he' : (0 : ℤ) ≤ e := Int.natCast_nonneg e
  have hz : (9 : ℤ) * e ≤ 7 * d - 2 := by
    have hh : 9 * e + 2 ≤ 7 * d := by omega
    have hh' : (9 : ℤ) * e + 2 ≤ 7 * d := by exact_mod_cast hh
    linarith
  have hm := mul_nonneg (show 0 ≤ (7 : ℤ) * d - 2 - 9 * e by linarith)
    (show 0 ≤ (2 : ℤ) * (7 * d - 2 + 9 * e) + 9 * (d - 3) by linarith)
  have hp := mul_pos (show 0 < (d : ℤ) + 1 by linarith) (show 0 < (d : ℤ) + 19 by linarith)
  unfold Ptail
  nlinarith only [hm, hp]

private theorem endpoint_gap {d l : ℕ} (hl : 1 ≤ l) (hld : l < d) (hp : Ptail d l ≤ 0) :
    7 * l + 4 ≤ 25 * (d - l) := by
  let h := d - l
  have he : d = l + h := by dsimp [h]; omega
  have hhe : (d : ℤ) = (l : ℤ) + h := by exact_mod_cast he
  have hh : (1 : ℤ) ≤ h := by
    exact_mod_cast (show 1 ≤ h by dsimp [h]; omega)
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  by_contra! hcon
  have hs : (25 : ℤ) * h < 7 * l + 4 := by exact_mod_cast hcon
  have hm := mul_pos (show 0 < (7 : ℤ) * l - 25 * h + 4 by linarith)
    (show 0 < (7 : ℤ) * l + 4 * h - 4 by linarith)
  have hn := mul_nonneg (show 0 ≤ (h : ℤ) - 1 by linarith)
    (show 0 ≤ (2 : ℤ) * h + 33 by linarith)
  unfold Ptail at hp
  rw [hhe] at hp
  nlinarith only [hp, hm, hn]

/-- Choose the endpoint by taking the maximum of the allowed integer tail ranks.
The floor of the auxiliary point `(7d-2)/9` proves the required lower bound
without formalizing the square-root expression for the endpoint. -/
theorem rangeToEndpoint : RangeToEndpoint := by
  intro n k hr hk
  let d := n - k
  have hkn := hr.2.1
  have hstrict := hr.2.2.1
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hn : n = d + k := by dsimp [d]; omega
  have hc := (comparison_sign hk hd).1.mp (hr.2.2.2 hk)
  change comparisonP d k ≤ 0 at hc
  have hku := k_le_two_d hd hc
  let S := (Finset.range d).filter fun l => Ptail d l ≤ 0
  let e := (7 * d - 2) / 9
  obtain ⟨he₁, he₂, he₃, he₄⟩ := floor_point d hd
  have he : e ∈ S := mem_filter.mpr ⟨mem_range.mpr he₂, he₄⟩
  let l := S.max' ⟨e, he⟩
  have hlmem : l ∈ S := S.max'_mem _
  have hle : e ≤ l := S.le_max' _ he
  have hld : l < d := mem_range.mp (mem_filter.mp hlmem).1
  have hlp := (mem_filter.mp hlmem).2
  have hl1 : 1 ≤ l := he₁.trans hle
  have hlower : 7 * d ≤ 9 * l + 10 := by omega
  have hupper : d ≤ 2 * l := by
    by_cases h : 4 ≤ d
    · omega
    · have hh : d = 2 ∨ d = 3 := by omega
      rcases hh with hh | hh
      · have e1 : e = 1 := by simp [e, hh]
        omega
      · have e2 : e = 2 := by simp [e, hh]
        omega
  let p : EndpointParameters := ⟨d, l, hd, hl1, hld, hupper, hlp, endpoint_gap hl1 hld hlp, hlower⟩
  have hdim : n ≤ p.n := by
    by_cases hdl : d + 1 ≤ k
    · let j := k - (d + 1)
      have hkj : k = d + j + 1 := by dsimp [j]; omega
      have hjd : j < d := by omega
      have hjP : Ptail d j ≤ 0 := (comparisonP_eq_tail hkj).symm ▸ hc
      have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hjd, hjP⟩
      have hjl : j ≤ l := S.le_max' _ hjS
      change n ≤ d + l + d + 1
      omega
    · change n ≤ d + l + d + 1
      omega
  refine ⟨p, rfl, hdim, ?_⟩
  intro heq
  have hkl : k = d + l + 1 := by
    change n = d + l + d + 1 at heq
    omega
  change Ptail d l = 0 ↔ _
  rw [← comparisonP_eq_tail hkl]
  exact (comparison_sign hk hd).2.symm

end FranklWangUniform
