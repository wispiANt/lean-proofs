module

public import CancellativeFive.Expansion

@[expose] public section

/-! Cauchy–Schwarz and Maclaurin bounds for the stationary expansion near the uniform vector.

Layer identities over a support `S` with `∑ uᵢ = 0`: `∑_P σ(P) = ∑_T σ(T) = 0`,
`∑_P σ(P)² = (t−2)w`, `∑_T σ(T)² = (binom(t−1,2) − (t−2))w`,
`∑_T σ(T)u(T) = ∑uᵢ⁴ − w²/2`, `∑_T u(T) = p/3`, and Maclaurin
`∑_{|A|=k} u(A)² ≤ binom(t,k)(w/t)^k`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Incidence

open Finset CancellativeFive.Weighted

variable {V : Type*} [DecidableEq V]

/-- Supersets of `B` of size `k` inside `S`. -/
theorem super_count {S B : Finset V} (hB : B ⊆ S) {k : ℕ} (hk : B.card ≤ k) :
    ((S.powersetCard k).filter (B ⊆ ·)).card = (S.card - B.card).choose (k - B.card) := by
  rw [← card_sdiff_of_subset hB, ← card_powersetCard]
  apply card_nbij' (fun A => A \ B) (fun C => C ∪ B)
  · intro A hA
    rw [mem_coe, mem_filter, mem_powersetCard] at hA
    rw [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hA.1.1 le_rfl, by rw [card_sdiff_of_subset hA.2, hA.1.2]⟩
  · intro C hC
    rw [mem_coe, mem_powersetCard] at hC
    rw [mem_coe, mem_filter, mem_powersetCard]
    have dj : Disjoint C B := by
      rw [disjoint_left]; intro v hv hvB; exact (mem_sdiff.mp (hC.1 hv)).2 hvB
    refine ⟨⟨union_subset (hC.1.trans sdiff_subset) hB, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint dj, hC.2]; omega
  · intro A hA
    rw [mem_coe, mem_filter] at hA
    exact sdiff_union_of_subset hA.2
  · intro C hC
    rw [mem_coe, mem_powersetCard] at hC
    have dj : Disjoint C B := by
      rw [disjoint_left]; intro v hv hvB; exact (mem_sdiff.mp (hC.1 hv)).2 hvB
    exact union_sdiff_cancel_right dj

/-- Nested layer sums. -/
theorem nested (S : Finset V) {j k : ℕ} (hjk : j ≤ k) (g : Finset V → ℝ) :
    ∑ A ∈ S.powersetCard k, ∑ B ∈ A.powersetCard j, g B
      = ((S.card - j).choose (k - j) : ℝ) * ∑ B ∈ S.powersetCard j, g B := by
  have e : ∀ A ∈ S.powersetCard k, ∑ B ∈ A.powersetCard j, g B
      = ∑ B ∈ S.powersetCard j, if B ⊆ A then g B else 0 := by
    intro A hA
    rw [← sum_filter]
    congr 1
    ext B; simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans (mem_powersetCard.mp hA).1, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  rw [sum_congr rfl e, sum_comm, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hB' := mem_powersetCard.mp hB
  rw [super_count hB'.1 (by omega), hB'.2]; ring

theorem pc_one (A : Finset V) (f : V → ℝ) :
    ∑ i ∈ A, f i = ∑ B ∈ A.powersetCard 1, ∑ i ∈ B, f i := by
  rw [powersetCard_one, sum_map]
  simp

theorem layer_one (S : Finset V) {k : ℕ} (hk : 1 ≤ k) (f : V → ℝ) :
    ∑ A ∈ S.powersetCard k, ∑ i ∈ A, f i
      = ((S.card - 1).choose (k - 1) : ℝ) * ∑ i ∈ S, f i := by
  rw [sum_congr rfl fun A _ => pc_one A f, nested S hk, ← pc_one]

/-- Flags `(i ∈ A)` against `(i, A ∖ i)`. -/
theorem flag (S : Finset V) (k : ℕ) (F : V → Finset V → ℝ) :
    ∑ A ∈ S.powersetCard (k + 1), ∑ i ∈ A, F i (A.erase i)
      = ∑ i ∈ S, ∑ B ∈ (S.erase i).powersetCard k, F i B := by
  have e : ∀ A ∈ S.powersetCard (k + 1), ∑ i ∈ A, F i (A.erase i)
      = ∑ i ∈ S, if i ∈ A then F i (A.erase i) else 0 := by
    intro A hA
    rw [← sum_filter]
    congr 1
    ext i; simp only [mem_filter]
    exact ⟨fun h => ⟨(mem_powersetCard.mp hA).1 h, h⟩, fun h => h.2⟩
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  apply sum_nbij' (fun A => A.erase i) (fun B => insert i B)
  · intro A hA
    rw [mem_filter, mem_powersetCard] at hA
    rw [mem_powersetCard]
    exact ⟨erase_subset_erase i hA.1.1, by rw [card_erase_of_mem hA.2, hA.1.2]; rfl⟩
  · intro B hB
    rw [mem_powersetCard] at hB
    rw [mem_filter, mem_powersetCard]
    have hiB : i ∉ B := fun h => (mem_erase.mp (hB.1 h)).1 rfl
    exact ⟨⟨insert_subset hi (hB.1.trans (erase_subset i S)),
      by rw [card_insert_of_notMem hiB, hB.2]⟩, mem_insert_self i B⟩
  · intro A hA
    rw [mem_filter] at hA
    exact insert_erase hA.2
  · intro B hB
    rw [mem_powersetCard] at hB
    exact erase_insert fun h => (mem_erase.mp (hB.1 h)).1 rfl
  · intro A _; rfl

/-- Incidences between `k`-sets and edges, real-valued. -/
theorem dcountR {G : Finset (Finset V)} {S : Finset V} (hs : Sys G S) (k : ℕ)
    (f : Finset V → Finset V → ℝ) :
    ∑ A ∈ S.powersetCard k, ∑ E ∈ star G A, f A E = ∑ E ∈ G, ∑ A ∈ E.powersetCard k, f A E := by
  unfold star
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  rw [← sum_filter]
  congr 1
  ext A; simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩; exact ⟨⟨h'.trans (hs.sub E hE), h⟩, h'⟩

/-- `H_k = ∑_{|A|=k} D(A) u(A)`. -/
theorem Hj_deg {G : Finset (Finset V)} {S : Finset V} (hs : Sys G S) (u : V → ℝ) (k : ℕ) :
    Hj G u k = ∑ A ∈ S.powersetCard k, (D G A : ℝ) * ∏ i ∈ A, u i := by
  have := dcountR hs k (fun A _ => ∏ i ∈ A, u i)
  simp only [sum_const, nsmul_eq_mul] at this
  rw [Hj, ← this]; rfl

section Layers

variable [Fintype V] (S : Finset V) (u : V → ℝ)

theorem sig_zero (hu : ∑ i ∈ S, u i = 0) {k : ℕ} (hk : 1 ≤ k) :
    ∑ A ∈ S.powersetCard k, ∑ i ∈ A, u i = 0 := by
  rw [layer_one S hk, hu, mul_zero]

theorem e2_val (hu : ∑ i ∈ S, u i = 0) : 2 * esym S 2 u = -∑ i ∈ S, u i ^ 2 := by
  rw [(newton S u).2.1, hu]; ring

theorem e3_val (hu : ∑ i ∈ S, u i = 0) : 3 * esym S 3 u = ∑ i ∈ S, u i ^ 3 := by
  have := (newton S u).2.2
  rw [hu] at this; linarith

/-- `∑_{|A|=k} σ(A)² = (binom(t−1,k−1) − binom(t−2,k−2)) w`. -/
theorem sq_layer (hu : ∑ i ∈ S, u i = 0) {k : ℕ} (hk : 2 ≤ k) :
    ∑ A ∈ S.powersetCard k, (∑ i ∈ A, u i) ^ 2
      = (((S.card - 1).choose (k - 1) : ℝ) - ((S.card - 2).choose (k - 2) : ℝ))
        * ∑ i ∈ S, u i ^ 2 := by
  have e : ∀ A : Finset V, (∑ i ∈ A, u i) ^ 2 = ∑ i ∈ A, u i ^ 2 + 2 * esym A 2 u := by
    intro A; rw [(newton A u).2.1]; ring
  simp_rw [e]
  rw [sum_add_distrib, layer_one S (by omega), ← mul_sum]
  unfold esym
  rw [nested S hk, ← esym, ← mul_assoc, mul_comm 2, mul_assoc, e2_val S u hu]
  ring

/-- `∑_T σ(T) u(T) = ∑ uᵢ⁴ − w²/2`. -/
theorem cross3 (hu : ∑ i ∈ S, u i = 0) :
    ∑ T ∈ S.powersetCard 3, (∑ i ∈ T, u i) * ∏ i ∈ T, u i
      = ∑ i ∈ S, u i ^ 4 - (∑ i ∈ S, u i ^ 2) ^ 2 / 2 := by
  have e : ∀ T ∈ S.powersetCard 3, (∑ i ∈ T, u i) * ∏ i ∈ T, u i
      = ∑ i ∈ T, u i ^ 2 * ∏ k ∈ T.erase i, u k := by
    intro T _
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase T u hi]; ring
  rw [sum_congr rfl e, flag S 2 (fun i B => u i ^ 2 * ∏ k ∈ B, u k)]
  have e2 : ∀ i ∈ S, ∑ B ∈ (S.erase i).powersetCard 2, u i ^ 2 * ∏ k ∈ B, u k
      = u i ^ 2 * (-(∑ i ∈ S, u i ^ 2) / 2 + u i ^ 2) := by
    intro i hi
    rw [← mul_sum, ← esym]
    congr 1
    have ins := esym_insert (A := S.erase i) (j := i) (notMem_erase i S) 1 u
    rw [insert_erase hi] at ins
    have one := (newton (S.erase i) u).1
    have se : ∑ k ∈ S.erase i, u k = -u i := by
      have := add_sum_erase S u hi; linarith
    have := e2_val S u hu
    rw [one, se] at ins
    linarith
  rw [sum_congr rfl e2]
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  have : ∀ i ∈ S, u i ^ 2 * u i ^ 2 = u i ^ 4 := fun i _ => by ring
  rw [sum_congr rfl this]
  ring

/-- **Maclaurin on squares.** -/
theorem mac_sq (k : ℕ) (hk : 1 ≤ k) :
    ∑ A ∈ S.powersetCard k, (∏ i ∈ A, u i) ^ 2
      ≤ (S.card.choose k : ℝ) * ((∑ i ∈ S, u i ^ 2) / S.card) ^ k := by
  set w := ∑ i ∈ S, u i ^ 2 with hw
  have w0 : 0 ≤ w := sum_nonneg fun i _ => sq_nonneg _
  rcases w0.lt_or_eq with wpos | wz
  · set y : V → ℝ := fun i => u i ^ 2 / w with hy
    have m := maclaurin_on S k (x := y) (fun i _ => by positivity)
      (by show ∑ i ∈ S, u i ^ 2 / w = 1
          simp only [div_eq_mul_inv]; rw [← sum_mul, ← hw, mul_inv_cancel₀ wpos.ne'])
    have e : ∀ A ∈ S.powersetCard k, (∏ i ∈ A, u i) ^ 2 = w ^ k * ∏ i ∈ A, y i := by
      intro A hA
      rw [← prod_pow, hy]
      simp only
      rw [prod_div_distrib, prod_const, (mem_powersetCard.mp hA).2]
      field_simp
    rw [sum_congr rfl e, ← mul_sum]
    have : ∑ A ∈ S.powersetCard k, ∏ i ∈ A, y i = esym S k y := rfl
    rw [this]
    calc w ^ k * esym S k y ≤ w ^ k * ((S.card.choose k : ℝ) / (S.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left m (by positivity)
      _ = _ := by rw [div_pow]; ring
  · have u0 : ∀ i ∈ S, u i = 0 := by
      intro i hi
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp wz.symm i hi
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    rw [← wz, zero_div, zero_pow (by omega), mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro A hA
    have hA' := mem_powersetCard.mp hA
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < A.card)
    rw [prod_eq_zero hi (u0 i (hA'.1 hi))]; ring

end Layers

theorem cs_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt ((∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq s f g))

theorem cs_abs {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i * g i| ≤ Real.sqrt ((∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2) :=
  Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq s f g)

/-- Weighted Cauchy for two blocks. -/
theorem two_block {A₁ A₂ X a Y c κ : ℝ} (hκ : 0 < κ) (X0 : 0 ≤ X) (a0 : 0 ≤ a) (Y0 : 0 ≤ Y)
    (c0 : 0 ≤ c) (h₁ : A₁ ^ 2 ≤ X * a) (h₂ : A₂ ^ 2 ≤ Y * c) :
    A₁ + A₂ ≤ Real.sqrt ((X + κ * Y) * (a + c / κ)) := by
  rcases le_or_gt (A₁ + A₂) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq h.le]
  apply Real.sqrt_le_sqrt
  set P := X * (c / κ)
  set Q := κ * Y * a
  have P0 : 0 ≤ P := by positivity
  have Q0 : 0 ≤ Q := by positivity
  have PQ : P * Q = (X * a) * (Y * c) := by
    simp only [P, Q]; field_simp
  have m : (A₁ * A₂) ^ 2 ≤ P * Q := by
    rw [PQ, mul_pow]; exact mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
  have k : 2 * (A₁ * A₂) ≤ P + Q := by
    have : (2 * (A₁ * A₂)) ^ 2 ≤ (P + Q) ^ 2 := by nlinarith [sq_nonneg (P - Q)]
    have := Real.abs_le_sqrt this
    rw [Real.sqrt_sq (by positivity)] at this
    exact (le_abs_self _).trans this
  have e : (X + κ * Y) * (a + c / κ) = X * a + Y * c + P + Q := by
    simp only [P, Q]; field_simp; ring
  rw [e]; nlinarith

theorem D_le_one {G : Finset (Finset V)} {S : Finset V} (hs : Sys G S) {A : Finset V}
    (hA : 4 ≤ A.card) : D G A ≤ 1 := by
  unfold D
  apply card_le_one.mpr
  intro E hE F hF
  have hE' := mem_star.mp hE
  have hF' := mem_star.mp hF
  exact hs.uniq E hE'.1 F hF'.1 (hA.trans (card_le_card (subset_inter hE'.2 hF'.2)))

theorem sq_sum_ge [Fintype V] (S : Finset V) (u : V → ℝ) :
    ∑ i ∈ S, u i ^ 4 ≤ (∑ i ∈ S, u i ^ 2) ^ 2 := by
  rw [pow_two (∑ i ∈ S, u i ^ 2), sum_mul]
  refine sum_le_sum fun i hi => ?_
  have : u i ^ 2 ≤ ∑ j ∈ S, u j ^ 2 :=
    single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) hi
  nlinarith [sq_nonneg (u i)]

theorem Hj_one {G : Finset (Finset V)} (u : V → ℝ) : Hj G u 1 = ∑ E ∈ G, ∑ i ∈ E, u i := by
  unfold Hj
  refine sum_congr rfl fun E _ => ?_
  rw [powersetCard_one, sum_map]
  simp

section Near

open CancellativeFive.Weighted

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Near-uniform bound**: for a joint variance bound with pair
weight one and triple weight `κ`, and any split `b ≥ 0`,
`t⁵λ ≤ m + √(B h) − c p/6 + w²/8 + √((binom(t,4)−5m) binom(t,4)(w/t)⁴)
  + (3/2)√(m binom(t,5)(w/t)⁵)`. -/
theorem near_bound {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    {cP cT κ Bv b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b)
    (hvar : ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℝ) - cP) ^ 2
      + κ * ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℝ) - cT) ^ 2 ≤ Bv) :
    let t : ℝ := (supp x).card
    let w := ∑ i ∈ supp x, (t * x i - 1) ^ 2
    let p := ∑ i ∈ supp x, (t * x i - 1) ^ 3
    let m : ℝ := (inSupp H x).card
    t ^ 5 * poly H x ≤ m + Real.sqrt (Bv * (((1/2 - b) / 4) ^ 2
        * ((((supp x).card - 1).choose 1 : ℝ) - (((supp x).card - 2).choose 0 : ℝ)) * w
        + (1 / κ) * ((b / 6) ^ 2 * ((((supp x).card - 1).choose 2 : ℝ)
            - (((supp x).card - 2).choose 1 : ℝ)) * w
          + b * w ^ 2 / 12 + ((supp x).card.choose 3 : ℝ) * (w / t) ^ 3 / 4)))
      - cT * p / 6 + w ^ 2 / 8
      + Real.sqrt ((((supp x).card.choose 4 : ℝ) - 5 * m)
          * (((supp x).card.choose 4 : ℝ) * (w / t) ^ 4))
      + 3 / 2 * Real.sqrt (m * (((supp x).card.choose 5 : ℝ) * (w / t) ^ 5)) := by
  intro t w p m
  set S := supp x with hS
  set G := inSupp H x with hG
  set u : W → ℝ := fun i => t * x i - 1 with hu
  have hs : Sys G S := sys_of_max hc hx
  have hw : w = ∑ i ∈ S, u i ^ 2 := rfl
  have hp : p = ∑ i ∈ S, u i ^ 3 := rfl
  have hu0 : ∑ i ∈ S, u i = 0 := by
    simp only [hu]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have := sum_supp x id rfl
    simp only [id] at this
    rw [this, hx.1.1.2, mul_one]
    exact sub_self _
  have ex := expansion_max hc hx
  -- the fixed-size layers
  set σ : Finset W → ℝ := fun A => ∑ i ∈ A, u i with hσ
  set π : Finset W → ℝ := fun A => ∏ i ∈ A, u i with hπ
  have h5 : ∀ E ∈ G, E.card = 5 := hs.five
  have hPs : ∑ P ∈ S.powersetCard 2, (D G P : ℝ) * σ P = 4 * Hj G u 1 := by
    have := dcountR hs 2 (fun P _ => σ P)
    simp only [sum_const, nsmul_eq_mul] at this
    unfold D
    rw [this, Hj_one, mul_sum]
    refine sum_congr rfl fun E hE => ?_
    rw [layer_one E (by norm_num), h5 E hE]; norm_num
  have hTs : ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * σ T = 6 * Hj G u 1 := by
    have := dcountR hs 3 (fun T _ => σ T)
    simp only [sum_const, nsmul_eq_mul] at this
    unfold D
    rw [this, Hj_one, mul_sum]
    refine sum_congr rfl fun E hE => ?_
    rw [layer_one E (by norm_num), h5 E hE]; norm_num [Nat.choose]
  have h3 := Hj_deg hs u 3
  have h4 := Hj_deg hs u 4
  have h5' := Hj_deg hs u 5
  have sP0 : ∑ P ∈ S.powersetCard 2, σ P = 0 := sig_zero S u hu0 (by norm_num)
  have sT0 : ∑ T ∈ S.powersetCard 3, σ T = 0 := sig_zero S u hu0 (by norm_num)
  have e3 : ∑ T ∈ S.powersetCard 3, π T = p / 3 := by
    have := e3_val S u hu0
    rw [← hp] at this
    unfold esym at this
    simp only [hπ]; linarith
  -- block decomposition of H₁/2 − H₃/2
  set α := (1/2 - b) / 4 with hα
  set cf : Finset W → ℝ := fun T => b / 6 * σ T - π T / 2 with hcf
  set A₁ := ∑ P ∈ S.powersetCard 2, (α * σ P) * ((D G P : ℝ) - cP) with hA₁
  set A₂ := ∑ T ∈ S.powersetCard 3, cf T * ((D G T : ℝ) - cT) with hA₂
  have dec : Hj G u 1 / 2 - Hj G u 3 / 2 = A₁ + A₂ - cT * p / 6 := by
    have a1 : A₁ = α * ∑ P ∈ S.powersetCard 2, (D G P : ℝ) * σ P := by
      simp only [hA₁, mul_sub, sum_sub_distrib, mul_sum]
      have : ∑ P ∈ S.powersetCard 2, α * σ P * cP = 0 := by
        rw [← sum_mul, ← mul_sum, sP0]; ring
      rw [this, sub_zero]
      exact sum_congr rfl fun P _ => by ring
    have a2 : A₂ = b / 6 * ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * σ T
        - 1 / 2 * ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * π T
        - cT * (b / 6 * ∑ T ∈ S.powersetCard 3, σ T - 1 / 2 * ∑ T ∈ S.powersetCard 3, π T) := by
      simp only [hA₂, hcf, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [a1, a2, hPs, hTs, sT0, e3, h3]
    simp only [hα, hπ]
    ring
  -- Cauchy bounds for the two blocks
  have sq1 : A₁ ^ 2 ≤ (∑ P ∈ S.powersetCard 2, ((D G P : ℝ) - cP) ^ 2)
      * ∑ P ∈ S.powersetCard 2, (α * σ P) ^ 2 := by
    rw [mul_comm]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have sq2 : A₂ ^ 2 ≤ (∑ T ∈ S.powersetCard 3, ((D G T : ℝ) - cT) ^ 2)
      * ∑ T ∈ S.powersetCard 3, cf T ^ 2 := by
    rw [mul_comm]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have tb := two_block hκ (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) sq1 sq2
  have sα : ∑ P ∈ S.powersetCard 2, (α * σ P) ^ 2
      = α ^ 2 * (((S.card - 1).choose 1 : ℝ) - ((S.card - 2).choose 0 : ℝ)) * w := by
    simp only [mul_pow, ← mul_sum]
    rw [sq_layer S u hu0 (le_refl 2), hw]; ring
  have sc : ∑ T ∈ S.powersetCard 3, cf T ^ 2
      ≤ (b / 6) ^ 2 * (((S.card - 1).choose 2 : ℝ) - ((S.card - 2).choose 1 : ℝ)) * w
        + b * w ^ 2 / 12 + (S.card.choose 3 : ℝ) * (w / t) ^ 3 / 4 := by
    have ex2 : ∑ T ∈ S.powersetCard 3, cf T ^ 2
        = (b / 6) ^ 2 * ∑ T ∈ S.powersetCard 3, σ T ^ 2
          - b / 6 * ∑ T ∈ S.powersetCard 3, σ T * π T
          + 1 / 4 * ∑ T ∈ S.powersetCard 3, π T ^ 2 := by
      simp only [hcf, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [ex2]
    have l1 := sq_layer S u hu0 (k := 3) (by norm_num)
    have l2 := cross3 S u hu0
    have l3 := mac_sq S u 3 (by norm_num)
    have q0 : 0 ≤ ∑ i ∈ S, u i ^ 4 := sum_nonneg fun _ _ => by positivity
    simp only [hσ, hπ] at l1 l2 l3 ⊢
    rw [l1, l2, ← hw]
    rw [← hw] at l3
    norm_num at l3 ⊢
    nlinarith
  have w0 : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  have tpos : 0 < t := by
    have : 0 < S.card := by
      have := card_pos.mpr (show S.Nonempty from by
        by_contra h; rw [not_nonempty_iff_eq_empty] at h
        have := sum_supp x id rfl; simp only [id] at this
        rw [← hS, h, sum_empty, hx.1.1.2] at this; norm_num at this)
      exact this
    show (0 : ℝ) < (S.card : ℝ)
    exact_mod_cast this
  have Bv0 : 0 ≤ Bv := le_trans (by positivity) hvar
  have blocks : A₁ + A₂ ≤ Real.sqrt (Bv * (((1/2 - b) / 4) ^ 2
        * (((S.card - 1).choose 1 : ℝ) - ((S.card - 2).choose 0 : ℝ)) * w
        + (1 / κ) * ((b / 6) ^ 2 * (((S.card - 1).choose 2 : ℝ)
            - ((S.card - 2).choose 1 : ℝ)) * w
          + b * w ^ 2 / 12 + (S.card.choose 3 : ℝ) * (w / t) ^ 3 / 4))) := by
    refine tb.trans (Real.sqrt_le_sqrt ?_)
    have n1 : 0 ≤ ∑ P ∈ S.powersetCard 2, (α * σ P) ^ 2
        + (∑ T ∈ S.powersetCard 3, cf T ^ 2) / κ :=
      add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
        (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hκ.le)
    apply mul_le_mul hvar _ n1 Bv0
    rw [sα, hα]
    have := mul_le_mul_of_nonneg_left sc (one_div_pos.mpr hκ).le
    have e : (∑ T ∈ S.powersetCard 3, cf T ^ 2) / κ
        = 1 / κ * ∑ T ∈ S.powersetCard 3, cf T ^ 2 := by ring
    rw [e]; linarith
  -- fourth layer
  have hD4 : ∀ Q ∈ S.powersetCard 4, (D G Q : ℝ) ≤ 1 := fun Q hQ => by
    exact_mod_cast D_le_one hs (by rw [(mem_powersetCard.mp hQ).2])
  have hD5 : ∀ Q ∈ S.powersetCard 5, (D G Q : ℝ) ≤ 1 := fun Q hQ => by
    exact_mod_cast D_le_one hs (by rw [(mem_powersetCard.mp hQ).2]; norm_num)
  have sD : ∀ k, ∑ A ∈ S.powersetCard k, (D G A : ℝ) = m * (Nat.choose 5 k : ℝ) := by
    intro k
    have := congrArg (fun z : ℤ => (z : ℝ)) (sumD hs k)
    push_cast at this
    exact this
  have H4b : -Hj G u 4 ≤ w ^ 2 / 8 + Real.sqrt (((S.card.choose 4 : ℝ) - 5 * m)
      * ((S.card.choose 4 : ℝ) * (w / t) ^ 4)) := by
    rw [h4]
    have e4 : ∑ Q ∈ S.powersetCard 4, π Q = (3 * w ^ 2 - 6 * ∑ i ∈ S, u i ^ 4) / 24 := by
      have := newton4 S u
      rw [hu0, ← hw] at this
      unfold esym at this
      simp only [hπ]; linarith
    have split : -∑ Q ∈ S.powersetCard 4, (D G Q : ℝ) * π Q
        = -∑ Q ∈ S.powersetCard 4, π Q + ∑ Q ∈ S.powersetCard 4, (1 - (D G Q : ℝ)) * π Q := by
      simp only [sub_mul, one_mul, sum_sub_distrib]; ring
    simp only [hπ] at split e4 ⊢
    rw [split, e4]
    have q := sq_sum_ge S u
    rw [← hw] at q
    have cs := cs_le (S.powersetCard 4) (fun Q => 1 - (D G Q : ℝ)) (fun Q => ∏ i ∈ Q, u i)
    have s1 : ∑ Q ∈ S.powersetCard 4, (1 - (D G Q : ℝ)) ^ 2
        = (S.card.choose 4 : ℝ) - 5 * m := by
      have : ∀ Q ∈ S.powersetCard 4, (1 - (D G Q : ℝ)) ^ 2 = 1 - (D G Q : ℝ) := by
        intro Q hQ
        have h1 := hD4 Q hQ
        have h0 : (0 : ℝ) ≤ D G Q := Nat.cast_nonneg _
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D_le_one hs
          (by rw [(mem_powersetCard.mp hQ).2])) with h | h <;> simp [h]
      rw [sum_congr rfl this, sum_sub_distrib, sD 4, sum_const, card_powersetCard, nsmul_eq_mul,
        mul_one]
      norm_num [Nat.choose]; ring
    have s2 := mac_sq S u 4 (by norm_num)
    rw [s1] at cs
    have mono : Real.sqrt (((S.card.choose 4 : ℝ) - 5 * m)
          * ∑ Q ∈ S.powersetCard 4, (∏ i ∈ Q, u i) ^ 2)
        ≤ Real.sqrt (((S.card.choose 4 : ℝ) - 5 * m) * ((S.card.choose 4 : ℝ) * (w / t) ^ 4)) := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left (by rw [hw]; exact s2)
      rw [← s1]; exact sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have H5b : -(3 * Hj G u 5 / 2) ≤ 3 / 2 * Real.sqrt (m * ((S.card.choose 5 : ℝ) * (w / t) ^ 5)) := by
    rw [h5']
    have cs := cs_abs (S.powersetCard 5) (fun Q => (D G Q : ℝ)) (fun Q => ∏ i ∈ Q, u i)
    have s1 : ∑ Q ∈ S.powersetCard 5, (D G Q : ℝ) ^ 2 = m := by
      have : ∀ Q ∈ S.powersetCard 5, (D G Q : ℝ) ^ 2 = D G Q := by
        intro Q hQ
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D_le_one hs
          (by rw [(mem_powersetCard.mp hQ).2]; norm_num)) with h | h <;> simp [h]
      rw [sum_congr rfl this, sD 5]; norm_num
    rw [s1] at cs
    have s2 := mac_sq S u 5 (by norm_num)
    have mono : Real.sqrt (m * ∑ Q ∈ S.powersetCard 5, (∏ i ∈ Q, u i) ^ 2)
        ≤ Real.sqrt (m * ((S.card.choose 5 : ℝ) * (w / t) ^ 5)) := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left (by rw [hw]; exact s2) (by positivity)
    have := neg_abs_le (∑ Q ∈ S.powersetCard 5, (D G Q : ℝ) * ∏ i ∈ Q, u i)
    linarith
  rw [ex]
  have := dec
  linarith

end Near

end CancellativeFive.Incidence
