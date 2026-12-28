module

public import FixedProof.Scores.SizeC

@[expose] public section

/-! Lemma 44 for any integer valued cutoff in the clip. -/
open Finset

namespace Last.Sc
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}



theorem sum_step (φ : ℤ → ℝ) (a : ℤ) (k : ℕ) : ∑ j ∈ Ioc a (a + k), (φ j - φ (j - 1)) = φ (a + k) - φ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : Ioc a (a + (k + 1 : ℕ)) = insert (a + (k + 1 : ℕ)) (Ioc a (a + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; push_cast; omega
    rw [this, sum_insert (by simp), ih, show a + ((k + 1 : ℕ) : ℤ) - 1 = a + k by push_cast; ring]; ring

theorem sum_upto (φ : ℤ → ℝ) {A A' J : ℤ} (h1 : A ≤ J) (h2 : J ≤ A') :
    ∑ j ∈ Ioc A A', (if j ≤ J then (1 : ℝ) else 0) * (φ j - φ (j - 1)) = φ J - φ A := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h1)
  have e : J = A + k := by omega
  subst e
  rw [← sum_step φ A k]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  congr 1; ext x; simp only [mem_filter, mem_Ioc]; omega

/-- a value at a random place -/
theorem telescope (φ : ℤ → ℝ) {A A' J : ℤ} (h1 : A ≤ J) (h2 : J ≤ A') (h3 : A ≤ 0) (h4 : 0 ≤ A') :
    φ J - φ 0 = ∑ j ∈ Ioc A A', ((if j ≤ J then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) * (φ j - φ (j - 1)) := by
  simp only [sub_mul (if _ ≤ J then (1 : ℝ) else 0), sum_sub_distrib]
  rw [sum_upto φ h1 h2, sum_upto φ h3 h4]; ring

/-- one chain -/
theorem size_path (c : Cut r n t u d m K h η F) (hP : h * √(m : ℝ) ≤ 1) {A : ℕ} {L : ℕ} (hLA : L ≤ A) (hA3 : (A : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    (hA1 : (A : ℝ) ≤ m / (32 * r)) {T : ℤ} (h1 : -(A : ℤ) ≤ T) (h2 : T ≤ L) :
    |∑ j ∈ Ioc (-(A : ℤ)) L, ((if j ≤ T then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) * (weight n d m (rank K j) / weight n d m K) -
      (√(m : ℝ) * psi (lam r n m) (T / √(m : ℝ)) + h / v r * (T * (T + 1)))| ≤ Csz r * (|(T : ℝ)| * Er m h η |(T : ℝ)|) := by
  have h0 := c.hh
  have η0 := c.η0
  have r3 := c.r3
  let G : ℤ → ℝ := fun j => √(m : ℝ) * psi (lam r n m) (j / √(m : ℝ)) + h / v r * (j * (j + 1))
  have tel := telescope G h1 h2 (by omega) (by omega : (0 : ℤ) ≤ L)
  have G0 : G 0 = 0 := by simp [G, psi_zero]
  rw [G0, sub_zero] at tel
  change |_ - G T| ≤ _
  rw [tel, ← sum_sub_distrib]
  simp only [← mul_sub]
  have hTA : |(T : ℝ)| ≤ A := by rw [abs_le]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.trans (by exact_mod_cast hLA)⟩
  have C0 : 0 ≤ Csz r * Er m h η |(T : ℝ)| := by unfold Csz Er; positivity
  -- the ranks between `0` and `T`
  set I : Finset ℤ := Ioc (min 0 T) (max 0 T)
  have cI : (I.card : ℝ) = |(T : ℝ)| := by
    rw [Int.card_Ioc]
    rcases le_total 0 T with h | h
    · rw [min_eq_left h, max_eq_right h, sub_zero, abs_of_nonneg (by exact_mod_cast h)]; exact_mod_cast Int.toNat_of_nonneg h
    · rw [min_eq_right h, max_eq_left h, zero_sub, abs_of_nonpos (by exact_mod_cast h)]; exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr h)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ j ∈ Ioc (-(A : ℤ)) L, if j ∈ I then Csz r * Er m h η |(T : ℝ)| else 0 := by
        refine sum_le_sum fun j _ => ?_
        have hm : j ∈ I ↔ ¬((j ≤ T) ↔ (j ≤ 0)) := by simp only [I, mem_Ioc]; omega
        by_cases hj : j ∈ I
        · rw [ite_eq_left hj, abs_mul]
          have b1 : |((if j ≤ T then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0)| ≤ 1 := by split_ifs <;> norm_num
          have b2 : |j| ≤ |T| ∧ 1 ≤ |T| := by simp only [I, mem_Ioc] at hj; rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega
          have b3 : |(j : ℝ)| ≤ |(T : ℝ)| := by exact_mod_cast b2.1
          have b4 : (1 : ℝ) ≤ |(T : ℝ)| := by exact_mod_cast b2.2
          have b5 := ratio_incr c hP b4 b3 ((pow_le_pow_left₀ (abs_nonneg _) hTA 3).trans hA3) (hTA.trans hA1)
          have b6 : G j - G (j - 1) = ((√(m : ℝ) * psi (lam r n m) (j / √(m : ℝ)) + h / v r * (j * (j + 1))) -
              (√(m : ℝ) * psi (lam r n m) ((j - 1 : ℝ) / √(m : ℝ)) + h / v r * ((j - 1) * j))) := by simp only [G]; push_cast; ring
          rw [b6]
          exact (mul_le_mul b1 b5 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [ite_eq_right hj]
          have : (j ≤ T) ↔ (j ≤ 0) := by rw [hm] at hj; exact not_not.mp hj
          simp [this]
    _ ≤ ∑ j ∈ I, Csz r * Er m h η |(T : ℝ)| := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).2) fun _ _ _ => C0
    _ = _ := by rw [sum_const, nsmul_eq_mul, cI]; ring

/-- **Lemma 44**, for any integer valued cutoff `T` in the clip. If the ranks up to `T` have at least the mass of the block, up to `δ W_K`, then
`P E ψ(T/P) ≥ -(h/v) E T (T+1) - δ - error`. -/
theorem lemma44 (c : Cut r n t u d m K h η F) (hP : h * √(m : ℝ) ≤ 1) {A L : ℕ} (hLA : L ≤ A) (hA3 : (A : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    (hA1 : (A : ℝ) ≤ m / (32 * r)) {T : Equiv.Perm (Fin n) → ℤ} (hT : ∀ σ ∈ sides n m, -(A : ℤ) ≤ T σ ∧ T σ ≤ L) {δ : ℝ}
    (hs : -(δ * weight n d m K) ≤ ∑ j ∈ Ioc (-(A : ℤ)) L, weight n d m (rank K j) *
      (avg n m (fun σ => if j ≤ T σ then 1 else 0) - if j ≤ 0 then 1 else 0)) :
    -(h / v r) * avg n m (fun σ => (T σ : ℝ) * (T σ + 1)) - δ - Csz r * avg n m (fun σ => |(T σ : ℝ)| * Er m h η |(T σ : ℝ)|) ≤
      avg n m fun σ => √(m : ℝ) * psi (lam r n m) (T σ / √(m : ℝ)) := by
  have W0 := c.W0
  have e1 : ∑ j ∈ Ioc (-(A : ℤ)) L, weight n d m (rank K j) * (avg n m (fun σ => if j ≤ T σ then 1 else 0) - if j ≤ 0 then 1 else 0) =
      weight n d m K * avg n m fun σ => ∑ j ∈ Ioc (-(A : ℤ)) L,
        ((if j ≤ T σ then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) * (weight n d m (rank K j) / weight n d m K) := by
    rw [avg_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : ∀ σ, ((if j ≤ T σ then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) * (weight n d m (rank K j) / weight n d m K) =
        (weight n d m (rank K j) / weight n d m K) * ((if j ≤ T σ then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) := fun σ => mul_comm _ _
    simp only [this]
    rw [avg_mul, avg_sub, avg_const]
    field_simp
  rw [e1] at hs
  have e2 : -δ ≤ avg n m fun σ => ∑ j ∈ Ioc (-(A : ℤ)) L,
        ((if j ≤ T σ then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) * (weight n d m (rank K j) / weight n d m K) := by
    refine le_of_mul_le_mul_left ?_ W0; linarith
  have e3 := avg_mono (n := n) (m := m) fun σ hσ => sub_le_iff_le_add.mp (abs_le.mp (size_path c hP hLA hA3 hA1 (hT σ hσ).1 (hT σ hσ).2)).2
  rw [avg_add (fun σ => Csz r * (|(T σ : ℝ)| * Er m h η |(T σ : ℝ)|)), avg_mul (Csz r),
    avg_add (fun σ => √(m : ℝ) * psi (lam r n m) (T σ / √(m : ℝ))), avg_mul (h / v r)] at e3
  linarith

end Last.Sc
