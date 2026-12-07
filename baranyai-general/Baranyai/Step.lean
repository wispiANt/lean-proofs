module

public import Mathlib

/-!
# Baranyai (general class sizes): the stage invariant and the inductive step

Stage `m` (vertices `0, …, m-1` placed) is a multiplicity table `M j S` : how many members of
class `j` currently hold the partial set `S`. (This is the blueprint's cell form with the cells
of one class that hold the same set merged; see NOTES.md.)

The rounding lemma is taken as the hypothesis `hround`, the statement of
`Baranyai.rounding_fintype` (jtraverso/baranyai-theorem @0ff6d6f, BaranyaiLib/Rounding.lean:243).
-/

@[expose] public section

open Finset

namespace BaranyaiStep

variable {n k t : ℕ}

/-- Degree of vertex `x` in class `j`. -/
def deg (M : Fin t → Finset (Fin n) → ℕ) (j : Fin t) (x : Fin n) : ℕ :=
  ∑ S, if x ∈ S then M j S else 0

/-- Total size of the partial sets of class `j` (the blueprint's `P_j`). -/
def load (M : Fin t → Finset (Fin n) → ℕ) (j : Fin t) : ℕ :=
  ∑ S, M j S * S.card

/-- The stage invariant (blueprint G1–G5, plus the class sizes, which cells gave for free).
`q_j = k a_j / n`, `c_j = (k a_j + n - 1) / n`, `D_j = k a_j`. -/
structure Good (n k t : ℕ) (a : Fin t → ℕ) (m : ℕ) (M : Fin t → Finset (Fin n) → ℕ) : Prop where
  supp : ∀ j S, M j S ≠ 0 → (∀ x ∈ S, x.val < m) ∧ S.card ≤ k
  cover : ∀ S : Finset (Fin n), (∀ x ∈ S, x.val < m) → S.card ≤ k →
    ∑ j, M j S = (n - m).choose (k - S.card)
  size : ∀ j, ∑ S, M j S = a j
  degree : ∀ j (x : Fin n), x.val < m →
    k * a j / n ≤ deg M j x ∧ deg M j x ≤ (k * a j + n - 1) / n
  avg : ∀ j, k * a j / n * (n - m) + load M j ≤ k * a j ∧
    k * a j ≤ (k * a j + n - 1) / n * (n - m) + load M j

/-! ## Arithmetic -/

lemma q_le_c (D n : ℕ) : D / n ≤ (D + n - 1) / n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · exact Nat.div_le_div_right (by omega)

lemma c_le_q (D n : ℕ) (hn : 0 < n) : (D + n - 1) / n ≤ D / n + 1 :=
  calc (D + n - 1) / n ≤ (D + n) / n := Nat.div_le_div_right (by omega)
    _ = D / n + 1 := Nat.add_div_right D hn

lemma le_cn (D n : ℕ) (hn : 0 < n) : D ≤ (D + n - 1) / n * n := by
  have h1 := Nat.div_add_mod (D + n - 1) n
  have h2 := Nat.mod_lt (D + n - 1) hn
  rw [Nat.mul_comm] at h1
  generalize (D + n - 1) / n * n = P at *
  generalize (D + n - 1) % n = r at *
  omega

/-- Blueprint A2 (Lemmas 1–2): rounding the remaining average keeps it in `[q, c]`. -/
lemma avg_step {q c N' T d : ℕ} (hqc : q ≤ c) (hcq : c ≤ q + 1) (h1 : q * (N' + 1) ≤ T)
    (h2 : T ≤ c * (N' + 1)) (h3 : d * (N' + 1) < T + (N' + 1)) (h4 : T < (d + 1) * (N' + 1)) :
    q ≤ d ∧ d ≤ c ∧ q * N' + d ≤ T ∧ T ≤ c * N' + d := by
  have hqd : q ≤ d := by
    by_contra h
    push Not at h
    have : (d + 1) * (N' + 1) ≤ q * (N' + 1) := Nat.mul_le_mul_right _ h
    omega
  have hdc : d ≤ c := by
    by_contra h
    push Not at h
    have : (c + 1) * (N' + 1) ≤ d * (N' + 1) := Nat.mul_le_mul_right _ h
    nlinarith
  rcases (show c = q ∨ c = q + 1 by omega) with hc | hc <;>
    rcases (show d = q ∨ d = q + 1 by omega) with hd | hd <;> subst hc hd
  all_goals first
    | omega
    | (refine ⟨by omega, by omega, ?_, ?_⟩ <;> nlinarith)

/-- Real bounds from a floor-or-ceil rounding of `T / (N'+1)`. -/
lemma round_bounds {d T N' : ℕ} {y : ℝ} (hy : y = (T : ℝ) / ((N' + 1 : ℕ) : ℝ))
    (hd : (d : ℤ) = ⌊y⌋ ∨ (d : ℤ) = ⌈y⌉) :
    d * (N' + 1) < T + (N' + 1) ∧ T < (d + 1) * (N' + 1) := by
  have hpos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
  have h : (d : ℝ) - 1 < y ∧ y < d + 1 := by
    rcases hd with h | h
    · have h1 := Int.floor_le y
      have h2 := Int.lt_floor_add_one y
      rw [← h] at h1 h2
      push_cast at h1 h2
      constructor <;> linarith
    · have h1 := Int.ceil_lt_add_one y
      have h2 := Int.le_ceil y
      rw [← h] at h1 h2
      push_cast at h1 h2
      constructor <;> linarith
  rw [hy, lt_div_iff₀ hpos, div_lt_iff₀ hpos] at h
  push_cast at h
  constructor
  · have : (d : ℝ) * (N' + 1) < T + (N' + 1) := by nlinarith [h.1]
    exact_mod_cast this
  · exact_mod_cast h.2

lemma round_nat {z : ℤ} {e : ℕ} {y : ℝ} (hy : y = e) (h : z = ⌊y⌋ ∨ z = ⌈y⌉) : z = e := by
  subst hy
  rcases h with h | h <;> simpa using h

/-! ## Splitting sums over subsets by one vertex -/

lemma not_mem_of_mem_powerset_erase {v : Fin n} {T : Finset (Fin n)}
    (hT : T ∈ (univ.erase v).powerset) : v ∉ T := fun h => by
  have := (mem_powerset.mp hT) h
  simp at this

lemma sum_split {R : Type*} [AddCommMonoid R] (v : Fin n) (F : Finset (Fin n) → R) :
    ∑ S, F S = ∑ T ∈ (univ.erase v).powerset, (F T + F (insert v T)) := by
  have h : (univ : Finset (Finset (Fin n))) = (insert v (univ.erase v)).powerset := by
    rw [Finset.insert_erase (mem_univ v), Finset.powerset_univ]
  rw [h, Finset.sum_powerset_insert (by simp), Finset.sum_add_distrib]

lemma sum_eq_of_split {R : Type*} [AddCommMonoid R] (v : Fin n) {F G : Finset (Fin n) → R}
    (h : ∀ T, v ∉ T → F T + F (insert v T) = G T + G (insert v T)) :
    ∑ S, F S = ∑ S, G S := by
  rw [sum_split v F, sum_split v G]
  exact Finset.sum_congr rfl (fun T hT => h T (not_mem_of_mem_powerset_erase hT))

/-! ## Base stage -/

/-- Stage 0: every member of class `j` holds the empty set. -/
def M0 (a : Fin t → ℕ) : Fin t → Finset (Fin n) → ℕ := fun j S => if S = ∅ then a j else 0

theorem good_zero (a : Fin t → ℕ) (ha : ∑ j, a j = n.choose k) :
    Good n k t a 0 (M0 a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j S h
    by_cases hS : S = ∅
    · subst hS; simp
    · simp [M0, hS] at h
  · intro S hS _
    have : S = ∅ := by
      ext x
      constructor
      · intro hx; exact absurd (hS x hx) (by omega)
      · intro hx; simp at hx
    subst this
    simp [M0, ha]
  · intro j; simp [M0]
  · intro j x hx; omega
  · intro j
    have hl : load (n := n) (M0 a) j = 0 := by simp [load, M0]
    rw [hl, Nat.sub_zero, add_zero, add_zero]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hD : k * a j = 0 := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · simp [hk]
        · have h1 := Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _) (mem_univ j)
          rw [ha, Nat.choose_eq_zero_of_lt hk] at h1
          have : a j = 0 := by omega
          simp [this]
      rw [hD]; simp
    · exact ⟨Nat.div_mul_le_self _ _, le_cn _ _ hn⟩

/-! ## The step from stage `m` to stage `m + 1` -/

theorem good_succ
    (hround : ∀ {α β : Type} [Fintype α] [Fintype β] (A : α → β → ℝ),
      ∃ B : α → β → ℤ,
        (∀ i j, B i j = ⌊A i j⌋ ∨ B i j = ⌈A i j⌉) ∧
        (∀ i, ∑ j, B i j = ⌊∑ j, A i j⌋ ∨ ∑ j, B i j = ⌈∑ j, A i j⌉) ∧
        (∀ j, ∑ i, B i j = ⌊∑ i, A i j⌋ ∨ ∑ i, B i j = ⌈∑ i, A i j⌉) ∧
        (∑ i, ∑ j, B i j = ⌊∑ i, ∑ j, A i j⌋ ∨ ∑ i, ∑ j, B i j = ⌈∑ i, ∑ j, A i j⌉))
    {a : Fin t → ℕ} {m : ℕ} {M : Fin t → Finset (Fin n) → ℕ} (hM : Good n k t a m M)
    (hm : m < n) : ∃ M', Good n k t a (m + 1) M' := by
  classical
  obtain ⟨N', hN'⟩ : ∃ N', n - m = N' + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v.val = m := ⟨⟨m, hm⟩, rfl⟩
  have hn0 : 0 < n := by omega
  have hpos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
  -- the fractional matrix: class `j`, set `S`
  let x : Fin t → Finset (Fin n) → ℝ :=
    fun j S => ((M j S * (k - S.card) : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)
  obtain ⟨B, hBe, hBr, hBc, -⟩ := hround x
  have hx0 : ∀ j S, 0 ≤ x j S := fun j S => by positivity
  -- a held set still has room: k - |S| ≤ n - m
  have hle : ∀ j S, M j S ≠ 0 → k - S.card ≤ N' + 1 := by
    intro j S h
    obtain ⟨h1, h2⟩ := hM.supp j S h
    have hc := hM.cover S h1 h2
    rw [hN'] at hc
    have hp : 0 < (N' + 1).choose (k - S.card) := by
      rw [← hc]
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero h)
        (Finset.single_le_sum (f := fun i => M i S) (fun _ _ => Nat.zero_le _) (mem_univ j))
    by_contra hlt
    push Not at hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at hp
    omega
  have hxM : ∀ j S, x j S ≤ (M j S : ℝ) := by
    intro j S
    rcases Nat.eq_zero_or_pos (M j S) with h | h
    · simp [x, h]
    · show ((M j S * (k - S.card) : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ) ≤ (M j S : ℝ)
      rw [div_le_iff₀ hpos]
      have : M j S * (k - S.card) ≤ M j S * (N' + 1) := Nat.mul_le_mul_left _ (hle j S h.ne')
      exact_mod_cast this
  have hB0 : ∀ j S, 0 ≤ B j S := by
    intro j S
    rcases hBe j S with h | h <;> rw [h]
    · exact Int.floor_nonneg.mpr (hx0 j S)
    · exact Int.ceil_nonneg (hx0 j S)
  have hBM : ∀ j S, B j S ≤ M j S := by
    intro j S
    have hc : ⌈x j S⌉ ≤ (M j S : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hxM j S)
    rcases hBe j S with h | h <;> rw [h]
    · exact le_trans (Int.floor_le_ceil _) hc
    · exact hc
  have hBz : ∀ j S, x j S = 0 → B j S = 0 := by
    intro j S h
    rcases hBe j S with h' | h' <;> rw [h', h] <;> simp
  obtain ⟨Bn, hBn⟩ : ∃ Bn : Fin t → Finset (Fin n) → ℕ, ∀ j S, (Bn j S : ℤ) = B j S :=
    ⟨fun j S => (B j S).toNat, fun j S => Int.toNat_of_nonneg (hB0 j S)⟩
  have hBnM : ∀ j S, Bn j S ≤ M j S := by
    intro j S
    have h1 := hBn j S
    have h2 := hBM j S
    omega
  have hBnpos : ∀ j S, Bn j S ≠ 0 → M j S ≠ 0 ∧ S.card < k := by
    intro j S h
    by_contra hc
    have h0 : M j S * (k - S.card) = 0 := by
      rcases Nat.eq_zero_or_pos (M j S) with h1 | h1
      · simp [h1]
      · have : k - S.card = 0 := by
          by_contra h2
          exact hc ⟨h1.ne', by omega⟩
        simp [this]
    have hx : x j S = 0 := by simp only [x, h0, Nat.cast_zero, zero_div]
    have h1 := hBz j S hx
    have h2 := hBn j S
    omega
  have hMv : ∀ j S, v ∈ S → M j S = 0 := by
    intro j S hvS
    by_contra h
    have := (hM.supp j S h).1 v hvS
    omega
  have hBnv : ∀ j S, v ∈ S → Bn j S = 0 := by
    intro j S hvS
    have h1 := hBnM j S
    have h2 := hMv j S hvS
    omega
  -- column sums (one per set `S`)
  have hcol : ∀ S : Finset (Fin n), (∀ y ∈ S, y.val < m) → S.card < k →
      ∑ j, Bn j S = N'.choose (k - S.card - 1) := by
    intro S h1 h2
    have hx : ∑ j, x j S = ((N'.choose (k - S.card - 1) : ℕ) : ℝ) := by
      simp only [x]
      rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.sum_mul, hM.cover S h1 h2.le, hN']
      obtain ⟨r, hr⟩ : ∃ r, k - S.card = r + 1 := ⟨k - S.card - 1, by omega⟩
      have e : (N' + 1) * N'.choose r = (N' + 1).choose (r + 1) * (r + 1) :=
        Nat.add_one_mul_choose_eq N' r
      rw [hr, Nat.add_sub_cancel, ← e, Nat.cast_mul]
      exact mul_div_cancel_left₀ _ hpos.ne'
    have hz := round_nat hx (hBc S)
    have hs : ∑ j, B j S = ((∑ j, Bn j S : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact (Finset.sum_congr rfl fun j _ => hBn j S).symm
    rw [hs] at hz
    exact_mod_cast hz
  -- row sums (one per class `j`): the A2 bounds
  have hrow : ∀ j, k * a j / n ≤ ∑ S, Bn j S ∧ ∑ S, Bn j S ≤ (k * a j + n - 1) / n ∧
      k * a j / n * N' + ∑ S, Bn j S ≤ ∑ S, M j S * (k - S.card) ∧
      ∑ S, M j S * (k - S.card) ≤ (k * a j + n - 1) / n * N' + ∑ S, Bn j S := by
    intro j
    have hTP : ∑ S, M j S * (k - S.card) + load M j = k * a j := by
      rw [load, ← Finset.sum_add_distrib, ← hM.size j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : M j S = 0
      · simp [h]
      · have := (hM.supp j S h).2
        rw [← Nat.mul_add, Nat.sub_add_cancel this, Nat.mul_comm]
    have hav := hM.avg j
    rw [hN'] at hav
    have hrx : ∑ S, x j S = ((∑ S, M j S * (k - S.card) : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ) := by
      simp only [x]
      rw [← Finset.sum_div, ← Nat.cast_sum]
    have hs : ∑ S, B j S = ((∑ S, Bn j S : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact (Finset.sum_congr rfl fun S _ => hBn j S).symm
    have hd := hBr j
    rw [hs] at hd
    obtain ⟨h3, h4⟩ := round_bounds hrx hd
    exact avg_step (q_le_c _ _) (c_le_q _ _ hn0) (by omega) (by omega) h3 h4
  -- the new table: members chosen by `Bn` get vertex `v`
  obtain ⟨M', hM'⟩ : ∃ M' : Fin t → Finset (Fin n) → ℕ, ∀ j S,
      M' j S = if v ∈ S then Bn j (S.erase v) else M j S - Bn j S := ⟨_, fun _ _ => rfl⟩
  have hload : ∀ j, load M' j = load M j + ∑ S, Bn j S := by
    intro j
    rw [load, load, ← Finset.sum_add_distrib]
    apply sum_eq_of_split v
    intro T hT
    have hc : (insert v T).card = T.card + 1 := by
      rw [Finset.card_insert_eq_ite]; simp [hT]
    simp only [hM', hT, mem_insert_self, ↓reduceIte, erase_insert hT, hc,
      hMv j _ (mem_insert_self v T), hBnv j _ (mem_insert_self v T)]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hBnM j T)
    rw [he, Nat.add_sub_cancel_left]
    ring
  refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
  · -- supp
    intro j S h
    rw [hM'] at h
    by_cases hvS : v ∈ S
    · simp only [hvS, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := hBnpos j _ h
      obtain ⟨h3, _⟩ := hM.supp j _ h1
      have hc := Finset.card_erase_of_mem hvS
      have hc1 : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
      refine ⟨fun y hy => ?_, by omega⟩
      by_cases hyv : y = v
      · subst hyv; omega
      · have := h3 y (mem_erase.mpr ⟨hyv, hy⟩); omega
    · simp only [hvS, ↓reduceIte] at h
      have h1 : M j S ≠ 0 := by omega
      obtain ⟨h3, h4⟩ := hM.supp j S h1
      exact ⟨fun y hy => by have := h3 y hy; omega, h4⟩
  · -- cover
    intro S hS hk
    have hN1 : n - (m + 1) = N' := by omega
    rw [hN1]
    simp only [hM']
    by_cases hvS : v ∈ S
    · simp only [hvS, ↓reduceIte]
      have hreg : ∀ y ∈ S.erase v, y.val < m := by
        intro y hy
        obtain ⟨hyv, hyS⟩ := mem_erase.mp hy
        have h1 := hS y hyS
        have h2 : y.val ≠ m := fun h => hyv (Fin.ext (by omega))
        omega
      have hc := Finset.card_erase_of_mem hvS
      have hc1 : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
      rw [hcol _ hreg (by omega)]
      congr 1
      omega
    · simp only [hvS, ↓reduceIte]
      have hreg : ∀ y ∈ S, y.val < m := by
        intro y hy
        have h1 := hS y hy
        have h2 : y.val ≠ m := fun h => hvS (by rw [show y = v from Fin.ext (by omega)] at hy; exact hy)
        omega
      have hsum : ∑ j, (M j S - Bn j S) + ∑ j, Bn j S = ∑ j, M j S := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hBnM j S)
      rw [hM.cover S hreg hk, hN'] at hsum
      by_cases hlt : S.card < k
      · rw [hcol S hreg hlt] at hsum
        obtain ⟨r, hr⟩ : ∃ r, k - S.card = r + 1 := ⟨k - S.card - 1, by omega⟩
        rw [hr, Nat.add_sub_cancel, Nat.choose_succ_succ] at hsum
        simp only [Nat.succ_eq_add_one] at hsum
        rw [hr]
        omega
      · have hz : ∑ j, Bn j S = 0 :=
          Finset.sum_eq_zero fun j _ => by
            by_contra h
            exact hlt (hBnpos j S h).2
        have e : k - S.card = 0 := by omega
        rw [hz, e] at hsum
        rw [e]
        simpa using hsum
  · -- size
    intro j
    rw [← hM.size j]
    apply sum_eq_of_split v
    intro T hT
    simp only [hM', hT, mem_insert_self, ↓reduceIte, erase_insert hT,
      hMv j _ (mem_insert_self v T)]
    have := hBnM j T
    omega
  · -- degree
    intro j y hy
    by_cases hyv : y.val = m
    · have hyv' : y = v := Fin.ext (by omega)
      subst hyv'
      have hd : deg M' j y = ∑ S, Bn j S := by
        unfold deg
        apply sum_eq_of_split y
        intro T hT
        simp only [hM', hT, mem_insert_self, ↓reduceIte, erase_insert hT,
          hBnv j _ (mem_insert_self y T)]
        simp
      rw [hd]
      exact ⟨(hrow j).1, (hrow j).2.1⟩
    · have hyv' : y ≠ v := fun h => hyv (by rw [h]; exact hv)
      have hd : deg M' j y = deg M j y := by
        unfold deg
        apply sum_eq_of_split v
        intro T hT
        have hmem : (y ∈ insert v T) ↔ y ∈ T := by simp [Finset.mem_insert, hyv']
        simp only [hM', hT, mem_insert_self, ↓reduceIte, erase_insert hT, hmem,
          hMv j _ (mem_insert_self v T)]
        have := hBnM j T
        split_ifs <;> omega
      rw [hd]
      exact hM.degree j y (by omega)
  · -- avg
    intro j
    have hN1 : n - (m + 1) = N' := by omega
    rw [hN1, hload j]
    have hTP : ∑ S, M j S * (k - S.card) + load M j = k * a j := by
      rw [load, ← Finset.sum_add_distrib, ← hM.size j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : M j S = 0
      · simp [h]
      · have := (hM.supp j S h).2
        rw [← Nat.mul_add, Nat.sub_add_cancel this, Nat.mul_comm]
    obtain ⟨_, _, h5, h6⟩ := hrow j
    constructor <;> omega

/-- Every stage `m ≤ n` is reachable. At `m = n`, `Good` gives the decomposition. -/
theorem exists_good
    (hround : ∀ {α β : Type} [Fintype α] [Fintype β] (A : α → β → ℝ),
      ∃ B : α → β → ℤ,
        (∀ i j, B i j = ⌊A i j⌋ ∨ B i j = ⌈A i j⌉) ∧
        (∀ i, ∑ j, B i j = ⌊∑ j, A i j⌋ ∨ ∑ j, B i j = ⌈∑ j, A i j⌉) ∧
        (∀ j, ∑ i, B i j = ⌊∑ i, A i j⌋ ∨ ∑ i, B i j = ⌈∑ i, A i j⌉) ∧
        (∑ i, ∑ j, B i j = ⌊∑ i, ∑ j, A i j⌋ ∨ ∑ i, ∑ j, B i j = ⌈∑ i, ∑ j, A i j⌉))
    (a : Fin t → ℕ) (ha : ∑ j, a j = n.choose k) :
    ∀ m ≤ n, ∃ M : Fin t → Finset (Fin n) → ℕ, Good n k t a m M := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨_, good_zero a ha⟩
  | succ m ih =>
    intro hm
    obtain ⟨M, hM⟩ := ih (by omega)
    exact good_succ hround hM (by omega)

end BaranyaiStep
