module
public import OneSixteenth.SignOff
public import OneSixteenth.OffLocal

@[expose] public section


/-! TRIG's small-bias branch `4b² ≤ w` at density one sixteenth: the common core.

Put `a_j = 2·coe F {j}/√w`. The union bound and `OffLocal` give `Σ_{j∈B} coe F {j} < 31/8` for
every four coordinates `B`, hence `Σ_{j∈B} a_j < 3.9` once `w > 3.96`, and so
`Σ_{j∈B} a_j² ≤ 3.81`. A sign certificate `12·exc 3 a ≤ K` and `first_of_exc` then give
`2√w ≤ 3 + 8K/12`. -/
namespace FangHuang
open Finset Real
variable {n : ℕ}

namespace TG

/-- Four numbers in `[0,1]` with sum at most `39/10` have squares summing to at most `381/100`. -/
theorem sq_four (B : Finset (Fin n)) (hB : B.card = 4) (a : Fin n → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) (hs : ∑ i ∈ B, a i ≤ 39/10) : ∑ i ∈ B, a i ^ 2 ≤ 381/100 := by
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i ∈ B, (1 - a i) := ⟨_, rfl⟩
  have hD1 : D = 4 - ∑ i ∈ B, a i := by
    rw [hD, sum_sub_distrib]; simp [hB]
  have e : ∑ i ∈ B, a i ^ 2 = 4 - 2 * D + ∑ i ∈ B, (1 - a i) ^ 2 := by
    have : ∑ i ∈ B, a i ^ 2 = ∑ i ∈ B, (1 - 2 * (1 - a i) + (1 - a i) ^ 2) :=
      sum_congr rfl fun i _ => by ring
    rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hD]; simp [hB]
  have q1 : ∑ i ∈ B, (1 - a i) ^ 2 ≤ D ^ 2 := hD ▸
    sum_sq_le_sq_sum_of_nonneg fun i _ => by linarith [h1 i]
  have q2 : ∑ i ∈ B, (1 - a i) ^ 2 ≤ D := hD ▸
    sum_le_sum fun i _ => by nlinarith [h1 i, h0 i]
  rw [e]
  have : 1/10 ≤ D := by linarith
  by_cases hc : D ≤ 19/10
  · nlinarith
  · linarith

/-- `coe F {j}` through the number of members with `x j = true`. -/
theorem coe_single_eq (F : Finset (Vertex n)) (j : Fin n) (hc : (0:ℝ) < F.card) :
    coe F {j} = 1 - 2 * (F.filter fun x => x j = true).card / F.card := by
  unfold coe
  simp_rw [chi_single]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have := card_filter_add_card_filter_not (s := F) (fun x => x j = true)
  have e : ((F.filter fun x => ¬ (x j = true)).card : ℝ) = F.card - (F.filter fun x => x j = true).card := by
    rw [← this]; push_cast; ring
  rw [e]; field_simp; ring

theorem n_ge_four (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) : 4 ≤ n := by
  have h : (2:ℕ)^n = 16 * F.card := by exact_mod_cast hF
  by_contra hc
  have : 0 < 2^n := by positivity
  interval_cases n <;> omega

/-- **Union bound.** Off the local region, any four biases sum to less than `31/8`. -/
theorem union_off (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hoff : OffLocal F)
    (B : Finset (Fin n)) (hB : B.card = 4) : ∑ j ∈ B, coe F {j} < 31/8 := by
  classical
  have hc := card_pos16 F hF
  have h4 := n_ge_four F hF
  have hl := hoff B (fun _ => false) hB
  set C := F.filter fun x => ∀ i ∈ B, x i = false
  have p : (2:ℝ)^n = 2^(n-4) * 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_add, Nat.sub_add_cancel h4]
  have hl' : 16 * (C.card:ℝ) < 15 * F.card := by
    have : ((16 * C.card : ℕ):ℝ) < ((15 * 2^(n-4) : ℕ):ℝ) := by exact_mod_cast hl
    push_cast at this
    have e : (2:ℝ)^(n-4) = F.card := by linarith
    linarith
  have sub : F \ C ⊆ B.biUnion fun j => F.filter fun x => x j = true := by
    intro x hx
    rw [mem_sdiff, mem_filter] at hx
    push Not at hx
    obtain ⟨i, hi, hxi⟩ := hx.2 hx.1
    rw [mem_biUnion]
    exact ⟨i, hi, mem_filter.mpr ⟨hx.1, by simpa using hxi⟩⟩
  have c1 : ((F \ C).card : ℝ) ≤ ∑ j ∈ B, ((F.filter fun x => x j = true).card : ℝ) := by
    have := (card_le_card sub).trans card_biUnion_le
    exact_mod_cast this
  have c2 : ((F \ C).card : ℝ) = F.card - C.card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    push_cast [Nat.cast_sub (card_le_card (filter_subset _ F))]; ring
  have e : ∑ j ∈ B, coe F {j} = 4 - 2 * (∑ j ∈ B, ((F.filter fun x => x j = true).card : ℝ)) / F.card := by
    simp_rw [coe_single_eq F _ hc]
    rw [sum_sub_distrib, sum_const, hB, ← sum_div, ← mul_sum]; simp
  rw [e]
  have : (F.card:ℝ) / 16 < ∑ j ∈ B, ((F.filter fun x => x j = true).card : ℝ) := by linarith
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hc]
  linarith

/-- The τ-free first-level bound from a sign certificate. -/
theorem sqrt_bound (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hw : 0 < lev F 1) (K : ℝ)
    (hK : 12 * exc 3 (fun j => 2 / √(lev F 1) * coe F {j}) ≤ K) :
    2 * √(lev F 1) ≤ 3 + 8 * K / 12 := by
  classical
  have hc := card_pos16 F hF
  have hs : 0 < √(lev F 1) := sqrt_pos.mpr hw
  have hsum : ∑ i, ft (ind 16 F) {i} ^ 2 = √(lev F 1) ^ 2 := by
    rw [sq_sqrt hw.le, lev_one]; simp_rw [ft_eq_coe F hF]
  have hB : exc 3 (fun i => 2 / √(lev F 1) * ft (ind 16 F) {i}) ≤ K / 12 := by
    simp_rw [ft_eq_coe F hF]; linarith
  have key := first_of_exc 16 3 2 (K/12) _ F (by norm_num) (by norm_num) (by norm_num) hs hsum hB
  have hA : ((F.filter fun x => anti x ∈ F).card : ℝ) ≥ 0 := Nat.cast_nonneg _
  have : (16 * ((F.card:ℝ) - (F.filter fun x => anti x ∈ F).card) / 2^n) ≤ 1 := by
    rw [hF, div_le_one (by positivity)]; linarith
  nlinarith

/-- **The core.** Largest bias `coe F {i}`, `4b² ≤ w`, `w > 3.97`. Then `a_j = 2 b_j/√w` satisfies
the hypotheses of `sign_off` and every cut `P` given, and a certificate `12·exc 3 a ≤ K` under them
gives `2√w ≤ 3 + 8K/12`. -/
theorem core (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hd : DownClosed F) (hoff : OffLocal F)
    (i : Fin n) (hmax : ∀ j, coe F {j} ≤ coe F {i}) (hsmall : 4 * coe F {i} ^ 2 ≤ lev F 1)
    (hw : 397/100 < lev F 1) (K : ℝ) (P : (Fin n → ℝ) → Prop)
    (hP : P fun j => 2 / √(lev F 1) * coe F {j})
    (cert : ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ^ 2 ≤ 10104/10000) → ∑ i, a i ^ 2 = 4 →
      (∀ B : Finset (Fin n), B.card = 4 → 19/100 ≤ ∑ i ∈ univ \ B, a i ^ 2) → P a → 12 * exc 3 a ≤ K) :
    2 * √(lev F 1) ≤ 3 + 8 * K / 12 := by
  classical
  set w := lev F 1 with hwdef
  have w0 : 0 < w := by linarith
  set s := √w with hsdef
  have hs : 0 < s := sqrt_pos.mpr w0
  have ss : s ^ 2 = w := sq_sqrt w0.le
  have s199 : 199/100 < s := by nlinarith
  set a : Fin n → ℝ := fun j => 2 / s * coe F {j} with ha
  have b0 (j) : 0 ≤ coe F {j} := coe_nonneg F hd j
  have a0 (j) : 0 ≤ a j := mul_nonneg (by positivity) (b0 j)
  have a1 (j) : a j ≤ 1 := by
    rw [ha]; dsimp only
    rw [div_mul_eq_mul_div, div_le_one hs]
    have := hmax j; have := b0 j; have := b0 i
    nlinarith
  have asum : ∑ j, a j ^ 2 = 4 := by
    rw [ha]; simp_rw [mul_pow, ← mul_sum, ← lev_one, ← hwdef, div_pow, ss]
    field_simp; norm_num
  refine sqrt_bound F hF w0 K (cert a a0 (fun j => by nlinarith [a0 j, a1 j]) asum ?_ hP)
  intro B hB
  have hu := union_off F hF hoff B hB
  have hsB : ∑ j ∈ B, a j ≤ 39/10 := by
    rw [ha]; dsimp only; rw [← mul_sum, div_mul_eq_mul_div, div_le_iff₀ hs]
    have := sum_nonneg fun j (_ : j ∈ B) => b0 j
    nlinarith
  have := sq_four B hB a a0 a1 hsB
  have := sum_sdiff (subset_univ B) (f := fun j => a j ^ 2)
  linarith

end TG
end FangHuang
