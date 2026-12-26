module

public import CancellativeFive.Near

@[expose] public section

/-! Light-vertex identities at 16 points.

With `δ_T = 6 − D(T) ≥ 0`, incidence gives `∑_{T⊇A} D(T) = binom(5−|A|, 3−|A|) D(A)`,
so `H_a = c_a e_a(S) − κ_a ∑_T δ_T e_a(T)` for `a ≤ 3`, and with `∑ j H_j = 0`,
`L = 336 − 7w + p/2 − H₅/4 − ∑_T δ_T f(T)`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Incidence

open Finset CancellativeFive.Weighted

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Finset (Finset V)} {S : Finset V}

/-- Degrees of supersets: `∑_{T ⊇ A, |T| = k} D(T) = binom(5−|A|, k−|A|) D(A)`. -/
theorem sum_super (hs : Sys G S) {A : Finset V} (k : ℕ) (hak : A.card ≤ k) :
    ∑ T ∈ (S.powersetCard k).filter (A ⊆ ·), (D G T : ℝ)
      = ((5 - A.card).choose (k - A.card) : ℝ) * D G A := by
  have e : ∀ T ∈ S.powersetCard k, (if A ⊆ T then (D G T : ℝ) else 0)
      = ∑ E ∈ star G T, if A ⊆ T then (1 : ℝ) else 0 := by
    intro T _; rw [sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]; rfl
  rw [sum_filter, sum_congr rfl e, dcountR hs k (fun T _ => if A ⊆ T then (1 : ℝ) else 0)]
  unfold D
  rw [Nat.cast_comm, ← nsmul_eq_mul, ← sum_const]
  have e2 : ∀ E ∈ G, ∑ T ∈ E.powersetCard k, (if A ⊆ T then (1 : ℝ) else 0)
      = if A ⊆ E then ((5 - A.card).choose (k - A.card) : ℝ) else 0 := by
    intro E hE
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h
    · rw [super_count h hak, hs.five E hE]
    · rw [filter_eq_empty_iff.mpr fun T hT hAT => h (hAT.trans (mem_powersetCard.mp hT).1)]
      simp
  rw [sum_congr rfl e2, ← sum_filter]
  rfl

/-- Exchange of a superset sum. -/
theorem swap_super (S : Finset V) (a k : ℕ) (g δ : Finset V → ℝ) :
    ∑ A ∈ S.powersetCard a, g A * ∑ T ∈ (S.powersetCard k).filter (A ⊆ ·), δ T
      = ∑ T ∈ S.powersetCard k, δ T * ∑ A ∈ T.powersetCard a, g A := by
  simp only [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  simp only [mul_ite, mul_zero]
  have : (S.powersetCard a).filter (· ⊆ T) = T.powersetCard a := by
    ext A; simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨h'.trans (mem_powersetCard.mp hT).1, h⟩, h'⟩
  rw [← sum_filter, this]
  exact sum_congr rfl fun _ _ => by ring


theorem esym_zero (A : Finset V) (u : V → ℝ) : esym A 0 u = 1 := by simp [esym]

/-- `H_a binom(5−a,3−a) = ∑_T D(T) e_a(T)` for `a ≤ 3`. -/
theorem Hj_triple (hs : Sys G S) (u : V → ℝ) {a : ℕ} (ha : a ≤ 3) :
    Hj G u a * ((5 - a).choose (3 - a) : ℝ) = ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * esym T a u := by
  rw [Hj_deg hs, sum_mul]
  have e : ∀ A ∈ S.powersetCard a, (D G A : ℝ) * (∏ i ∈ A, u i) * ((5 - a).choose (3 - a) : ℝ)
      = (∏ i ∈ A, u i) * ∑ T ∈ (S.powersetCard 3).filter (A ⊆ ·), (D G T : ℝ) := by
    intro A hA
    have hc := (mem_powersetCard.mp hA).2
    rw [sum_super hs 3 (by omega), hc]; ring
  rw [sum_congr rfl e, swap_super]
  rfl

/-- `∑_T e_a(T) = binom(t−a,3−a) e_a(S)`. -/
theorem esym_triple (S : Finset V) (u : V → ℝ) {a : ℕ} (ha : a ≤ 3) :
    ∑ T ∈ S.powersetCard 3, esym T a u = ((S.card - a).choose (3 - a) : ℝ) * esym S a u := by
  have := swap_super S a 3 (fun A => ∏ i ∈ A, u i) (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at this
  unfold esym
  rw [← this, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hAS, hc⟩ := mem_powersetCard.mp hA
  rw [super_count hAS (by omega), hc]; ring

/-- The triple weight `f(T) = 1/10 + e₁/8 + e₂/6 + e₃/4`. -/
noncomputable def fT (u : V → ℝ) (T : Finset V) : ℝ :=
  1 / 10 + esym T 1 u / 8 + esym T 2 u / 6 + esym T 3 u / 4

/-- **Light-vertex identity at 16 points.** With `δ_T = 6 − D(T)` and `∑ jH_j = 0`,
`L = 336 − 7w + p/2 − H₅/4 − ∑_T δ_T f(T)`. -/
theorem light_identity (hs : Sys G S) (hS : S.card = 16) (u : V → ℝ)
    (hu : ∑ i ∈ S, u i = 0)
    (hst : ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = 0) :
    ∑ E ∈ G, ∏ i ∈ E, (1 + u i)
      = 336 - 7 * ∑ i ∈ S, u i ^ 2 + (∑ i ∈ S, u i ^ 3) / 2 - Hj G u 5 / 4
        - ∑ T ∈ S.powersetCard 3, (6 - (D G T : ℝ)) * fT u T := by
  rw [layers_prod hs.five]
  rw [layers_deriv hs.five] at hst
  simp only [sum_range_succ, sum_range_zero] at hst ⊢
  have h0 := Hj_triple hs u (a := 0) (by norm_num)
  have h1 := Hj_triple hs u (a := 1) (by norm_num)
  have h2 := Hj_triple hs u (a := 2) (by norm_num)
  have h3 := Hj_triple hs u (a := 3) (by norm_num)
  have g0 := esym_triple S u (a := 0) (by norm_num)
  have g1 := esym_triple S u (a := 1) (by norm_num)
  have g2 := esym_triple S u (a := 2) (by norm_num)
  have g3 := esym_triple S u (a := 3) (by norm_num)
  rw [hS] at g0 g1 g2 g3
  have c1 : esym S 1 u = 0 := by rw [esym, powersetCard_one, sum_map]; simpa using hu
  have c2 := e2_val S u hu
  have c3 := e3_val S u hu
  have key : 120 * ∑ T ∈ S.powersetCard 3, (6 - (D G T : ℝ)) * fT u T
      = 12 * (6 * ∑ T ∈ S.powersetCard 3, esym T 0 u
          - ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * esym T 0 u)
        + 15 * (6 * ∑ T ∈ S.powersetCard 3, esym T 1 u
          - ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * esym T 1 u)
        + 20 * (6 * ∑ T ∈ S.powersetCard 3, esym T 2 u
          - ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * esym T 2 u)
        + 30 * (6 * ∑ T ∈ S.powersetCard 3, esym T 3 u
          - ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * esym T 3 u) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [fT, esym_zero]; ring
  rw [← h0, ← h1, ← h2, ← h3, g0, g1, g2, g3, esym_zero, c1] at key
  norm_num [Nat.choose] at hst key ⊢
  linear_combination (1 / 4 : ℝ) * hst + key / 120 + 7 * c2 + (1 / 2 : ℝ) * c3

/-- `∑_{|B|=k} e_a(B) = binom(t−a,k−a) e_a(S)`. -/
theorem esym_layer (S : Finset V) (u : V → ℝ) {a k : ℕ} (ha : a ≤ k) :
    ∑ T ∈ S.powersetCard k, esym T a u = ((S.card - a).choose (k - a) : ℝ) * esym S a u := by
  have := swap_super S a k (fun A => ∏ i ∈ A, u i) (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at this
  unfold esym
  rw [← this, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hAS, hc⟩ := mem_powersetCard.mp hA
  rw [super_count hAS (by omega), hc]; ring

theorem layers4 {E : Finset V} (hE : E.card = 4) (f : Finset V → ℝ) :
    ∑ t ∈ E.powerset, f t = ∑ j ∈ range 5, ∑ t ∈ E.powersetCard j, f t := by
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range 5) (fun t ht => by
    rw [mem_range]; have := card_le_card (mem_powerset.mp ht); omega) f]
  refine sum_congr rfl fun j _ => ?_
  rw [powersetCard_eq_filter]

/-- Triples through `i` are `i` plus a pair of the other points. -/
theorem reindex {i : V} (hi : i ∈ S) (φ : Finset V → ℝ) :
    ∑ T ∈ (S.powersetCard 3).filter ({i} ⊆ ·), φ T
      = ∑ B ∈ (S.erase i).powersetCard 2, φ (insert i B) := by
  symm
  apply sum_nbij' (insert i) (fun T => T.erase i)
  · intro B hB
    obtain ⟨hBS, hc⟩ := mem_powersetCard.mp hB
    have hiB : i ∉ B := fun h => by simpa using hBS h
    simp only [mem_filter, mem_powersetCard, singleton_subset_iff, mem_insert_self, and_true]
    refine ⟨insert_subset hi (hBS.trans (erase_subset _ _)), ?_⟩
    rw [card_insert_of_notMem hiB, hc]
  · intro T hT
    obtain ⟨⟨hTS, hc⟩, hiT⟩ := by simpa only [mem_filter, mem_powersetCard] using hT
    rw [singleton_subset_iff] at hiT
    simp only [mem_powersetCard]
    exact ⟨erase_subset_erase _ hTS, by rw [card_erase_of_mem hiT, hc]⟩
  · intro B hB
    have hiB : i ∉ B := fun h => by simpa using (mem_powersetCard.mp hB).1 h
    exact erase_insert hiB
  · intro T hT
    have : i ∈ T := by simpa using (mem_filter.mp hT).2
    exact insert_erase this
  · intro _ _; rfl

/-- Link version of `sum_super`. -/
theorem link_super (hs : Sys G S) {i : V} (hi : i ∈ S) {A : Finset V} (hA : A ⊆ S.erase i)
    (hak : A.card ≤ 2) :
    ∑ B ∈ ((S.erase i).powersetCard 2).filter (A ⊆ ·), (D G (insert i B) : ℝ)
      = ((4 - A.card).choose (2 - A.card) : ℝ) * D G (insert i A) := by
  have hiA : i ∉ A := fun h => by simpa using hA h
  have h1 := sum_super hs (A := insert i A) 3 (by rw [card_insert_of_notMem hiA]; omega)
  rw [card_insert_of_notMem hiA] at h1
  have e : (5 - (A.card + 1)) = 4 - A.card := by omega
  have e' : (3 - (A.card + 1)) = 2 - A.card := by omega
  rw [e, e'] at h1
  rw [← h1, sum_filter, sum_filter]
  have h2 := reindex hi (fun T => if insert i A ⊆ T then (D G T : ℝ) else 0)
  rw [sum_filter] at h2
  have h3 : ∑ B ∈ (S.erase i).powersetCard 2, (if insert i A ⊆ insert i B then (D G (insert i B) : ℝ) else 0)
      = ∑ B ∈ (S.erase i).powersetCard 2, (if A ⊆ B then (D G (insert i B) : ℝ) else 0) := by
    refine sum_congr rfl fun B _ => ?_
    simp only [insert_subset_insert_iff hiA]
  rw [← h3, ← h2]
  refine sum_congr rfl fun T _ => ?_
  by_cases hiT : {i} ⊆ T
  · simp only [hiT, ↓reduceIte]
  · have : ¬ insert i A ⊆ T := fun h => hiT (singleton_subset_iff.mpr (h (mem_insert_self _ _)))
    simp only [hiT, this, ↓reduceIte]

/-- The link layers: `∑_{E ∋ i} e_j(E∖i) = ∑_{|B|=j, i∉B} D(B+i) u(B)`. -/
theorem link_layer (hs : Sys G S) (i : V) (u : V → ℝ) (j : ℕ) :
    ∑ E ∈ star G {i}, esym (E.erase i) j u
      = ∑ B ∈ (S.erase i).powersetCard j, (D G (insert i B) : ℝ) * ∏ k ∈ B, u k := by
  unfold D esym star
  simp only [sum_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  have hES := hs.sub E hE
  by_cases hiE : {i} ⊆ E
  · rw [if_pos hiE, ← sum_filter]
    congr 1
    ext B
    have hsub : ∀ X : Finset V, B ⊆ X.erase i ↔ B ⊆ X ∧ i ∉ B := fun X =>
      ⟨fun h => ⟨h.trans (erase_subset _ _), fun h' => by simpa using h h'⟩,
        fun ⟨h1, h2⟩ x hx => mem_erase.mpr ⟨fun e => h2 (e ▸ hx), h1 hx⟩⟩
    simp only [mem_filter, mem_powersetCard, hsub, insert_subset_iff]
    rw [singleton_subset_iff] at hiE
    constructor
    · rintro ⟨hB, hc⟩
      exact ⟨⟨⟨hB.1.trans hES, hB.2⟩, hc⟩, hiE, hB.1⟩
    · rintro ⟨⟨⟨_, hiB⟩, hc⟩, _, hBE⟩
      exact ⟨⟨hBE, hiB⟩, hc⟩
  · rw [if_neg hiE]
    symm
    refine sum_eq_zero fun B _ => ?_
    rw [if_neg]
    exact fun h => hiE (singleton_subset_iff.mpr (h (mem_insert_self _ _)))

/-- `link_a binom(4−a,2−a) = ∑_{B} D(B+i) e_a(B)` for `a ≤ 2`. -/
theorem link_pair (hs : Sys G S) {i : V} (hi : i ∈ S) (u : V → ℝ) {a : ℕ} (ha : a ≤ 2) :
    (∑ E ∈ star G {i}, esym (E.erase i) a u) * ((4 - a).choose (2 - a) : ℝ)
      = ∑ B ∈ (S.erase i).powersetCard 2, (D G (insert i B) : ℝ) * esym B a u := by
  rw [link_layer hs, sum_mul]
  have e : ∀ A ∈ (S.erase i).powersetCard a,
      (D G (insert i A) : ℝ) * (∏ k ∈ A, u k) * ((4 - a).choose (2 - a) : ℝ)
      = (∏ k ∈ A, u k) * ∑ B ∈ ((S.erase i).powersetCard 2).filter (A ⊆ ·),
          (D G (insert i B) : ℝ) := by
    intro A hA
    obtain ⟨hAS, hc⟩ := mem_powersetCard.mp hA
    rw [link_super hs hi hAS (by omega), hc]; ring
  rw [sum_congr rfl e, swap_super]
  rfl

/-- The link weight `G(v,r) = 1/6 + (v+r)/3 + vr` of the pair `B = {v,r}`. -/
noncomputable def gB (u : V → ℝ) (B : Finset V) : ℝ := 1 / 6 + esym B 1 u / 3 + esym B 2 u

/-- **Vertex expansion at 16 points.** The link of `i` at the vector `1 + u`. -/
theorem vertex_identity (hs : Sys G S) (hS : S.card = 16) {i : V} (hi : i ∈ S) (u : V → ℝ)
    (hu : ∑ k ∈ S, u k = 0) :
    ∑ E ∈ star G {i}, ∏ k ∈ E.erase i, (1 + u k)
      = 105 - 28 * u i + 6 * u i ^ 2 - 3 * ∑ k ∈ S, u k ^ 2
        - ∑ B ∈ (S.erase i).powersetCard 2, (6 - (D G (insert i B) : ℝ)) * gB u B
        + ∑ E ∈ star G {i}, esym (E.erase i) 3 u + ∑ E ∈ star G {i}, esym (E.erase i) 4 u := by
  have e4 : ∀ E ∈ star G {i}, ∏ k ∈ E.erase i, (1 + u k)
      = ∑ j ∈ range 5, esym (E.erase i) j u := by
    intro E hE
    have hc : (E.erase i).card = 4 := by
      obtain ⟨hEG, hiE⟩ := mem_star.mp hE
      rw [card_erase_of_mem (singleton_subset_iff.mp hiE), hs.five E hEG]
    rw [prod_one_add, layers4 hc]; rfl
  rw [sum_congr rfl e4, sum_comm]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have h0 := link_pair hs hi u (a := 0) (by norm_num)
  have h1 := link_pair hs hi u (a := 1) (by norm_num)
  have h2 := link_pair hs hi u (a := 2) (by norm_num)
  have g0 := esym_layer (S.erase i) u (a := 0) (k := 2) (by norm_num)
  have g1 := esym_layer (S.erase i) u (a := 1) (k := 2) (by norm_num)
  have g2 := esym_layer (S.erase i) u (a := 2) (k := 2) (by norm_num)
  rw [card_erase_of_mem hi, hS] at g0 g1 g2
  have n1 := (newton (S.erase i) u).1
  have n2 := (newton (S.erase i) u).2.1
  rw [sum_erase_eq_sub hi, hu] at n1 n2
  rw [sum_erase_eq_sub hi] at n2
  have key : 6 * ∑ B ∈ (S.erase i).powersetCard 2, (6 - (D G (insert i B) : ℝ)) * gB u B
      = (6 * ∑ B ∈ (S.erase i).powersetCard 2, esym B 0 u
          - ∑ B ∈ (S.erase i).powersetCard 2, (D G (insert i B) : ℝ) * esym B 0 u)
        + 2 * (6 * ∑ B ∈ (S.erase i).powersetCard 2, esym B 1 u
          - ∑ B ∈ (S.erase i).powersetCard 2, (D G (insert i B) : ℝ) * esym B 1 u)
        + 6 * (6 * ∑ B ∈ (S.erase i).powersetCard 2, esym B 2 u
          - ∑ B ∈ (S.erase i).powersetCard 2, (D G (insert i B) : ℝ) * esym B 2 u) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    rw [gB, esym_zero]; ring
  rw [← h0, ← h1, ← h2, g0, g1, g2, esym_zero, n1] at key
  have z : ∀ E ∈ star G {i}, esym (E.erase i) 0 u = 1 := fun E _ => esym_zero _ _
  rw [sum_congr rfl z] at key ⊢
  norm_num [Nat.choose] at key ⊢
  linear_combination key / 6 + 3 * n2

/-! ### Remainder bounds -/

theorem esym_smul (S : Finset V) (k : ℕ) (c : ℝ) (x : V → ℝ) :
    esym S k (fun i => c * x i) = c ^ k * esym S k x := by
  unfold esym
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hT).2]

/-- Homogeneous Maclaurin: `t^k e_k(x) ≤ binom(t,k) (∑x)^k` for `x ≥ 0`. -/
theorem mac_hom (S : Finset V) (k : ℕ) {x : V → ℝ} (h0 : ∀ i ∈ S, 0 ≤ x i) :
    esym S k x * (S.card : ℝ) ^ k ≤ (S.card.choose k : ℝ) * (∑ i ∈ S, x i) ^ k := by
  set s := ∑ i ∈ S, x i
  have s0 : 0 ≤ s := sum_nonneg h0
  rcases s0.eq_or_lt with hs | hs
  · have hx : ∀ i ∈ S, x i = 0 := (sum_eq_zero_iff_of_nonneg h0).mp hs.symm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [esym]
    · have : esym S k x = 0 := by
        unfold esym
        refine sum_eq_zero fun T hT => ?_
        obtain ⟨hTS, hc⟩ := mem_powersetCard.mp hT
        obtain ⟨j, hj⟩ := card_pos.mp (hc ▸ hk : 0 < T.card)
        exact prod_eq_zero hj (hx j (hTS hj))
      rw [this, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg s0 _)
  · have hy0 : ∀ i ∈ S, 0 ≤ s⁻¹ * x i := fun i hi => mul_nonneg (inv_nonneg.mpr s0) (h0 i hi)
    have hy1 : ∑ i ∈ S, s⁻¹ * x i = 1 := by rw [← mul_sum, inv_mul_cancel₀ hs.ne']
    have m := maclaurin_on S k hy0 hy1
    rw [esym_smul, inv_pow] at m
    have hsk : 0 < s ^ k := pow_pos hs k
    rcases Nat.eq_zero_or_pos S.card with hc | hc
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [esym]
      · rw [hc]; simp only [Nat.cast_zero, zero_pow hk.ne', mul_zero]
        rw [show k = (k - 1) + 1 by omega, Nat.choose_zero_succ]; simp
    · have hck : (0 : ℝ) < (S.card : ℝ) ^ k := pow_pos (by exact_mod_cast hc) k
      rw [inv_mul_le_iff₀ hsk, mul_div_assoc', le_div_iff₀ hck] at m
      linarith

theorem esym_abs (S : Finset V) (k : ℕ) (u : V → ℝ) :
    |esym S k u| ≤ esym S k (fun i => |u i|) := by
  unfold esym
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun T _ => ?_))
  rw [abs_prod]

theorem sqrt15 : Real.sqrt 15 ≤ 38769 / 10000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem triple_le_one (hs : Sys G S) {i : V} {B : Finset V} (hB : B ∈ (S.erase i).powersetCard 3) :
    (D G (insert i B) : ℝ) ≤ 1 := by
  obtain ⟨hBS, hc⟩ := mem_powersetCard.mp hB
  have hiB : i ∉ B := fun h => by simpa using hBS h
  exact_mod_cast D_le_one hs (by rw [card_insert_of_notMem hiB, hc])

/-- `|R₃| ≤ 7.84 W^{3/2}` with `W = ∑_{k≠i} u_k²`. -/
theorem R3_bound (hs : Sys G S) (hS : S.card = 16) {i : V} (hi : i ∈ S) (u : V → ℝ) :
    |∑ E ∈ star G {i}, esym (E.erase i) 3 u|
      ≤ 784 / 100 * ((∑ k ∈ S.erase i, u k ^ 2) * Real.sqrt (∑ k ∈ S.erase i, u k ^ 2)) := by
  rw [link_layer hs]
  set W := ∑ k ∈ S.erase i, u k ^ 2
  have hc : (S.erase i).card = 15 := by rw [card_erase_of_mem hi, hS]
  have h1 : |∑ B ∈ (S.erase i).powersetCard 3, (D G (insert i B) : ℝ) * ∏ k ∈ B, u k|
      ≤ esym (S.erase i) 3 (fun k => |u k|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B hB => ?_)
    rw [abs_mul, abs_prod, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (triple_le_one hs hB)
  have h2 := mac_hom (S.erase i) 3 (x := fun k => |u k|) (fun _ _ => abs_nonneg _)
  rw [hc] at h2
  set a := ∑ k ∈ S.erase i, |u k|
  have a0 : 0 ≤ a := sum_nonneg fun _ _ => abs_nonneg _
  have W0 : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hW := Real.sq_sqrt W0
  have r0 := Real.sqrt_nonneg W
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  have q0 := Real.sqrt_nonneg (15 : ℝ)
  have hab : a ≤ Real.sqrt 15 * Real.sqrt W := by
    have := cs_le (S.erase i) (fun _ => (1 : ℝ)) (fun k => |u k|)
    simp only [one_mul, one_pow, sum_const, hc, sq_abs, nsmul_eq_mul, mul_one] at this
    rw [← Real.sqrt_mul (by norm_num)]
    exact_mod_cast this
  have h3 : a ^ 3 ≤ (Real.sqrt 15 * Real.sqrt W) ^ 3 := pow_le_pow_left₀ a0 hab 3
  have e3 : (Real.sqrt 15 * Real.sqrt W) ^ 3 = 15 * Real.sqrt 15 * (W * Real.sqrt W) := by
    rw [mul_pow]; rw [pow_succ (Real.sqrt 15), q, pow_succ (Real.sqrt W), hW]
  have s15 := sqrt15
  have p0 : 0 ≤ W * Real.sqrt W := mul_nonneg W0 r0
  norm_num [Nat.choose] at h2
  nlinarith [h1, h2, h3, e3, mul_le_mul_of_nonneg_right s15 p0]

/-- Triples at 16 points have degree at most six. -/
theorem triple_le_six (hs : Sys G S) (hS : S.card = 16) {T : Finset V} (hT : T ∈ S.powersetCard 3) :
    (D G T : ℝ) ≤ 6 := by
  obtain ⟨hTS, hc⟩ := mem_powersetCard.mp hT
  have := star3 hs hc hTS
  rw [hS] at this
  exact_mod_cast (by omega : D G T ≤ 6)

theorem link_triple_le_six (hs : Sys G S) (hS : S.card = 16) {i : V} (hi : i ∈ S) {B : Finset V}
    (hB : B ∈ (S.erase i).powersetCard 2) : (D G (insert i B) : ℝ) ≤ 6 := by
  obtain ⟨hBS, hc⟩ := mem_powersetCard.mp hB
  have hiB : i ∉ B := fun h => by simpa using hBS h
  refine triple_le_six hs hS (mem_powersetCard.mpr ⟨insert_subset hi (hBS.trans (erase_subset _ _)), ?_⟩)
  rw [card_insert_of_notMem hiB, hc]

/-- `D(i) ≤ 105`. -/
theorem vdeg_le (hs : Sys G S) (hS : S.card = 16) {i : V} (hi : i ∈ S) :
    ((star G {i}).card : ℝ) ≤ 105 := by
  have h := link_super hs hi (A := ∅) (empty_subset _) (by simp)
  rw [filter_true_of_mem (fun _ _ => empty_subset _)] at h
  simp only [card_empty, insert_empty_eq] at h
  have : ∑ B ∈ (S.erase i).powersetCard 2, (D G (insert i B) : ℝ)
      ≤ ∑ B ∈ (S.erase i).powersetCard 2, (6 : ℝ) := sum_le_sum fun B hB => link_triple_le_six hs hS hi hB
  rw [sum_const, card_powersetCard, card_erase_of_mem hi, hS, h] at this
  norm_num [Nat.choose] at this
  unfold D at this
  linarith

/-- `m ≤ 336`. -/
theorem edges_le (hs : Sys G S) (hS : S.card = 16) : (G.card : ℝ) ≤ 336 := by
  have h := Hj_triple hs (fun _ => (0 : ℝ)) (a := 0) (by norm_num)
  have h0 : Hj G (fun _ => (0 : ℝ)) 0 = G.card := by simp [Hj]
  rw [h0] at h
  have : ∑ T ∈ S.powersetCard 3, (D G T : ℝ) * esym T 0 (fun _ => (0 : ℝ))
      ≤ ∑ T ∈ S.powersetCard 3, (6 : ℝ) := sum_le_sum fun T hT => by
    rw [esym_zero, mul_one]; exact triple_le_six hs hS hT
  rw [← h, sum_const, card_powersetCard, hS] at this
  norm_num [Nat.choose] at this
  linarith

theorem esym_self {A : Finset V} {k : ℕ} (hA : A.card = k) (u : V → ℝ) :
    esym A k u = ∏ i ∈ A, u i := by
  rw [esym, ← hA, powersetCard_self, sum_singleton]

/-- `|R₄| ≤ 1.70 W²`. -/
theorem R4_bound (hs : Sys G S) (hS : S.card = 16) {i : V} (hi : i ∈ S) (u : V → ℝ) :
    |∑ E ∈ star G {i}, esym (E.erase i) 4 u| ≤ 17 / 10 * (∑ k ∈ S.erase i, u k ^ 2) ^ 2 := by
  set W := ∑ k ∈ S.erase i, u k ^ 2
  have W0 : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hc : (S.erase i).card = 15 := by rw [card_erase_of_mem hi, hS]
  have h1 := cs_abs (star G {i}) (fun _ => (1 : ℝ)) (fun E => esym (E.erase i) 4 u)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
  have e : ∀ E ∈ star G {i}, esym (E.erase i) 4 u ^ 2 = esym (E.erase i) 4 (fun k => u k ^ 2) := by
    intro E hE
    obtain ⟨hEG, hiE⟩ := mem_star.mp hE
    have hc4 : (E.erase i).card = 4 := by
      rw [card_erase_of_mem (singleton_subset_iff.mp hiE), hs.five E hEG]
    rw [esym_self hc4, esym_self hc4, prod_pow]
  have h1' := link_layer hs i (fun k => u k ^ 2) 4
  rw [sum_congr rfl e, h1'] at h1
  have h2 : ∑ B ∈ (S.erase i).powersetCard 4, (D G (insert i B) : ℝ) * ∏ k ∈ B, u k ^ 2
      ≤ esym (S.erase i) 4 (fun k => u k ^ 2) := by
    refine sum_le_sum fun B hB => ?_
    obtain ⟨hBS, hcB⟩ := mem_powersetCard.mp hB
    have hiB : i ∉ B := fun h => by simpa using hBS h
    have : (D G (insert i B) : ℝ) ≤ 1 := by
      exact_mod_cast D_le_one hs (by rw [card_insert_of_notMem hiB, hcB]; omega)
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => sq_nonneg _) this
  have h3 := mac_hom (S.erase i) 4 (x := fun k => u k ^ 2) (fun _ _ => sq_nonneg _)
  rw [hc] at h3
  norm_num [Nat.choose] at h3
  have hd := vdeg_le hs hS hi
  have hX : 0 ≤ ∑ B ∈ (S.erase i).powersetCard 4, (D G (insert i B) : ℝ) * ∏ k ∈ B, u k ^ 2 :=
    sum_nonneg fun B _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _)
  refine h1.trans ?_
  rw [show 17 / 10 * W ^ 2 = Real.sqrt ((17 / 10 * W ^ 2) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have : ((star G {i}).card : ℝ) * ∑ B ∈ (S.erase i).powersetCard 4,
      (D G (insert i B) : ℝ) * ∏ k ∈ B, u k ^ 2 ≤ 105 * (1365 * W ^ 4 / 50625) := by
    apply mul_le_mul hd (by linarith) hX (by norm_num)
  nlinarith [pow_nonneg W0 4]

/-- `|H₅| ≤ 1.2 w^{5/2}`. -/
theorem H5_bound (hs : Sys G S) (hS : S.card = 16) (u : V → ℝ) :
    |Hj G u 5| ≤ 12 / 10 * ((∑ k ∈ S, u k ^ 2) ^ 2 * Real.sqrt (∑ k ∈ S, u k ^ 2)) := by
  set w := ∑ k ∈ S, u k ^ 2
  have w0 : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  have e5 : Hj G u 5 = ∑ E ∈ G, 1 * ∏ k ∈ E, u k := by
    unfold Hj
    refine sum_congr rfl fun E hE => ?_
    rw [← esym, esym_self (hs.five E hE), one_mul]
  have h1 := cs_abs G (fun _ => (1 : ℝ)) (fun E => ∏ k ∈ E, u k)
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, ← prod_pow] at h1
  rw [e5]
  have h2 : ∑ E ∈ G, ∏ k ∈ E, u k ^ 2 ≤ esym S 5 (fun k => u k ^ 2) := by
    unfold esym
    apply sum_le_sum_of_subset_of_nonneg
    · intro E hE; exact mem_powersetCard.mpr ⟨hs.sub E hE, hs.five E hE⟩
    · intro _ _ _; exact prod_nonneg fun _ _ => sq_nonneg _
  have h3 := mac_hom S 5 (x := fun k => u k ^ 2) (fun _ _ => sq_nonneg _)
  rw [hS] at h3
  norm_num [Nat.choose] at h3
  have hm := edges_le hs hS
  have hX : 0 ≤ ∑ E ∈ G, ∏ k ∈ E, u k ^ 2 := sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
  refine h1.trans ?_
  have r := Real.sq_sqrt w0
  have r0 := Real.sqrt_nonneg w
  rw [show 12 / 10 * (w ^ 2 * Real.sqrt w) = Real.sqrt ((12 / 10 * (w ^ 2 * Real.sqrt w)) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have : (G.card : ℝ) * ∑ E ∈ G, ∏ k ∈ E, u k ^ 2 ≤ 336 * (4368 * w ^ 5 / 1048576) := by
    apply mul_le_mul hm (by linarith) hX (by norm_num)
  have e : (12 / 10 * (w ^ 2 * Real.sqrt w)) ^ 2 = 144 / 100 * w ^ 5 := by
    rw [mul_pow, mul_pow, r]; ring
  rw [e]
  nlinarith [pow_nonneg w0 5]

end CancellativeFive.Incidence
