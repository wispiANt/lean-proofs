module

public import CancellativeFive.Bounds

@[expose] public section

/-! The near-uniform range closed: at a minimal-support maximiser with `3125 λ ≥ 1`, `t = 15` is impossible,
and `t = 16` forces `w > 0.78`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Bounds

open Finset CancellativeFive.Weighted CancellativeFive.Incidence

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `near_bound` with the `h` factor written through `hR`. -/
theorem near_hR {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    {cP cT κ Bv b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b)
    (hvar : ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℝ) - cP) ^ 2
      + κ * ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℝ) - cT) ^ 2 ≤ Bv) :
    ((supp x).card : ℝ) ^ 5 * poly H x ≤ ((inSupp H x).card : ℝ)
      + Real.sqrt (Bv * hR ((((supp x).card - 1).choose 1 : ℝ) - (((supp x).card - 2).choose 0 : ℝ))
          ((((supp x).card - 1).choose 2 : ℝ) - (((supp x).card - 2).choose 1 : ℝ))
          ((supp x).card.choose 3 : ℝ) ((supp x).card : ℝ) κ b
          (∑ i ∈ supp x, (((supp x).card : ℝ) * x i - 1) ^ 2))
      - cT * (∑ i ∈ supp x, (((supp x).card : ℝ) * x i - 1) ^ 3) / 6
      + (∑ i ∈ supp x, (((supp x).card : ℝ) * x i - 1) ^ 2) ^ 2 / 8
      + Real.sqrt ((((supp x).card.choose 4 : ℝ) - 5 * ((inSupp H x).card : ℝ))
          * (((supp x).card.choose 4 : ℝ)
            * ((∑ i ∈ supp x, (((supp x).card : ℝ) * x i - 1) ^ 2) / ((supp x).card : ℝ)) ^ 4))
      + 3 / 2 * Real.sqrt (((inSupp H x).card : ℝ) * (((supp x).card.choose 5 : ℝ)
          * ((∑ i ∈ supp x, (((supp x).card : ℝ) * x i - 1) ^ 2) / ((supp x).card : ℝ)) ^ 5)) :=
  near_bound hc hx hκ hb hvar

theorem five_m_le {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x) :
    5 * (inSupp H x).card ≤ (supp x).card.choose 4 := by
  have hs := sys_of_max hc hx
  have e := sumD hs 4
  have le : ∑ A ∈ (supp x).powersetCard 4, (D (inSupp H x) A : ℤ)
      ≤ ∑ _A ∈ (supp x).powersetCard 4, (1 : ℤ) :=
    sum_le_sum fun A hA => by
      exact_mod_cast D_le_one hs (by rw [(mem_powersetCard.mp hA).2])
  rw [e, sum_const, card_powersetCard, nsmul_eq_mul, mul_one] at le
  have : Nat.choose 5 4 = 5 := by norm_num [Nat.choose]
  rw [this] at le
  push_cast at le
  omega

/-- **No minimal-support maximiser with `3125 λ ≥ 1` has 15 points.** -/
theorem not15 {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 15) : False := by
  set m := (inSupp H x).card with hm
  have var := variance15_max hc hx ht
  have s1 : 0 ≤ ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℤ) - 22) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℤ) - 5) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have m232 : m ≤ 232 := by
    have : (260 : ℤ) * m ≤ 60515 := by linarith
    omega
  have hvar : ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℝ) - 22) ^ 2
      + (d15.κ : ℝ) * ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℝ) - d15.cT) ^ 2
      ≤ (d15.B0 : ℝ) - d15.B1 * m := by
    have v : ((∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℤ) - 22) ^ 2
      + ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℤ) - 5) ^ 2 : ℤ) : ℝ)
        ≤ ((60515 - 260 * (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast var
    push_cast at v
    simp only [d15]; push_cast
    linarith
  have nb := near_hR hc hx (κ := (d15.κ : ℝ)) (b := (d15.b : ℝ)) (by simp only [d15]; norm_num)
    (by simp only [d15]; norm_num) hvar
  have tab := table_15 hc hx hl ht
  simp only [ht] at nb tab
  have k1 : (((15 - 1).choose 1 : ℕ) : ℝ) - (((15 - 2).choose 0 : ℕ) : ℝ) = (d15.k1 : ℝ) := by
    simp only [d15]; norm_num [Nat.choose]
  have k2 : (((15 - 1).choose 2 : ℕ) : ℝ) - (((15 - 2).choose 1 : ℕ) : ℝ) = (d15.k2 : ℝ) := by
    simp only [d15]; norm_num [Nat.choose]
  have k3 : (((15).choose 3 : ℕ) : ℝ) = (d15.c3 : ℝ) := by simp only [d15]; norm_num [Nat.choose]
  have k4 : (((15).choose 4 : ℕ) : ℝ) = (d15.c4 : ℝ) := by simp only [d15]; norm_num [Nat.choose]
  have k5 : (((15).choose 5 : ℕ) : ℝ) = (d15.c5 : ℝ) := by simp only [d15]; norm_num [Nat.choose]
  have kt : ((15 : ℕ) : ℝ) = (d15.t : ℝ) := by simp only [d15]; norm_num
  rw [k1, k2, k3, k4, k5, kt] at nb
  set w := ∑ i ∈ supp x, ((d15.t : ℝ) * x i - 1) ^ 2 with hw
  set p := ∑ i ∈ supp x, ((d15.t : ℝ) * x i - 1) ^ 3 with hp
  have e15 : ((15 : ℕ) : ℝ) = 15 := by norm_num
  have tw : ∑ i ∈ supp x, ((15 : ℝ) * x i - 1) ^ 2 = w := by
    rw [hw]; simp only [d15]; norm_num
  have tp : ∑ i ∈ supp x, ((15 : ℝ) * x i - 1) ^ 3 = p := by
    rw [hp]; simp only [d15]; norm_num
  simp only [tw, tp] at tab
  obtain ⟨wlt, pa, pb, pc, pd⟩ := tab
  have w0 : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  have lam : (d15.t : ℝ) ^ 5 / 3125 ≤ (d15.t : ℝ) ^ 5 * poly H x := by
    simp only [d15]; push_cast; linarith
  have h4 : (0 : ℝ) ≤ (d15.c4 : ℝ) - 5 * m := by
    have := five_m_le hc hx
    rw [ht] at this
    have : (5 * m : ℝ) ≤ ((15).choose 4 : ℕ) := by exact_mod_cast this
    rw [k4] at this; linarith
  have hB : (0 : ℝ) ≤ (d15.B0 : ℝ) - d15.B1 * m := by
    have : (m : ℝ) ≤ 232 := by exact_mod_cast m232
    simp only [d15]; push_cast; linarith
  have pos : 0 < d15.t := by simp only [d15]; norm_num
  have go : ∀ {wq pq : ℚ}, (List.range 233).all (ok d15 wq pq) = true → w ≤ wq → (pq : ℝ) ≤ p →
      False := by
    intro wq pq hok ww pp
    have := row_real d15 (M := 232) hok pos (by simp only [d15]; norm_num)
      (by simp only [d15]; norm_num) (by simp only [d15]; norm_num) (by simp only [d15]; norm_num)
      (by simp only [d15]; norm_num) (by simp only [d15]; norm_num) (by simp only [d15]; norm_num)
      (by simp only [d15]; norm_num) m232 hB h4 w0 ww pp nb
    linarith
  rcases le_or_gt w (61/100) with h1 | h1
  · exact go row15a (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt w (66/100) with h2 | h2
  · exact go row15b (by push_cast; linarith) (by push_cast; linarith [pb h1.le])
  rcases le_or_gt w (69/100) with h3 | h3
  · exact go row15c (by push_cast; linarith) (by push_cast; linarith [pc h2.le])
  · exact go row15d (by push_cast; linarith) (by push_cast; linarith [pd h3.le])

/-- **At 16 points with `3125 λ ≥ 1`, `w > 0.78`.** -/
theorem low16 {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 16) :
    78/100 < ∑ i ∈ supp x, ((16 : ℝ) * x i - 1) ^ 2 := by
  by_contra hw78
  push Not at hw78
  set m := (inSupp H x).card with hm
  have var := variance16_max hc hx ht
  have s1 : 0 ≤ ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℤ) - 28) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℤ) - 6) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have m232 : m ≤ 320 := by
    have : (420 : ℤ) * m ≤ 134400 := by linarith
    omega
  have hvar : ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℝ) - 28) ^ 2
      + (d16.κ : ℝ) * ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℝ) - d16.cT) ^ 2
      ≤ (d16.B0 : ℝ) - d16.B1 * m := by
    have v : ((∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℤ) - 28) ^ 2
      + 2 * ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℤ) - 6) ^ 2 : ℤ) : ℝ)
        ≤ ((134400 - 420 * (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast var
    push_cast at v
    simp only [d16]; push_cast
    linarith
  have nb := near_hR hc hx (κ := (d16.κ : ℝ)) (b := (d16.b : ℝ)) (by simp only [d16]; norm_num)
    (by simp only [d16]; norm_num) hvar
  have tab := table_16 hc hx hl ht
  simp only [ht] at nb tab
  have k1 : (((16 - 1).choose 1 : ℕ) : ℝ) - (((16 - 2).choose 0 : ℕ) : ℝ) = (d16.k1 : ℝ) := by
    simp only [d16]; norm_num [Nat.choose]
  have k2 : (((16 - 1).choose 2 : ℕ) : ℝ) - (((16 - 2).choose 1 : ℕ) : ℝ) = (d16.k2 : ℝ) := by
    simp only [d16]; norm_num [Nat.choose]
  have k3 : (((16).choose 3 : ℕ) : ℝ) = (d16.c3 : ℝ) := by simp only [d16]; norm_num [Nat.choose]
  have k4 : (((16).choose 4 : ℕ) : ℝ) = (d16.c4 : ℝ) := by simp only [d16]; norm_num [Nat.choose]
  have k5 : (((16).choose 5 : ℕ) : ℝ) = (d16.c5 : ℝ) := by simp only [d16]; norm_num [Nat.choose]
  have kt : ((16 : ℕ) : ℝ) = (d16.t : ℝ) := by simp only [d16]; norm_num
  rw [k1, k2, k3, k4, k5, kt] at nb
  set w := ∑ i ∈ supp x, ((d16.t : ℝ) * x i - 1) ^ 2 with hw
  set p := ∑ i ∈ supp x, ((d16.t : ℝ) * x i - 1) ^ 3 with hp
  have e15 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  have tw : ∑ i ∈ supp x, ((16 : ℝ) * x i - 1) ^ 2 = w := by
    rw [hw]; simp only [d16]; norm_num
  have tp : ∑ i ∈ supp x, ((16 : ℝ) * x i - 1) ^ 3 = p := by
    rw [hp]; simp only [d16]; norm_num
  simp only [tw, tp] at tab hw78
  obtain ⟨_, pa, _⟩ := tab
  have w0 : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  have lam : (d16.t : ℝ) ^ 5 / 3125 ≤ (d16.t : ℝ) ^ 5 * poly H x := by
    simp only [d16]; push_cast; linarith
  have h4 : (0 : ℝ) ≤ (d16.c4 : ℝ) - 5 * m := by
    have := five_m_le hc hx
    rw [ht] at this
    have : (5 * m : ℝ) ≤ ((16).choose 4 : ℕ) := by exact_mod_cast this
    rw [k4] at this; linarith
  have hB : (0 : ℝ) ≤ (d16.B0 : ℝ) - d16.B1 * m := by
    have : (m : ℝ) ≤ 320 := by exact_mod_cast m232
    simp only [d16]; push_cast; linarith
  have pos : 0 < d16.t := by simp only [d16]; norm_num
  have := row_real d16 (M := 320) row16 pos (by simp only [d16]; norm_num)
    (by simp only [d16]; norm_num) (by simp only [d16]; norm_num) (by simp only [d16]; norm_num)
    (by simp only [d16]; norm_num) (by simp only [d16]; norm_num) (by simp only [d16]; norm_num)
    (by simp only [d16]; norm_num) m232 hB h4 w0 (by push_cast; linarith)
    (by push_cast; linarith [pa hw78]) nb
  linarith

end CancellativeFive.Bounds
