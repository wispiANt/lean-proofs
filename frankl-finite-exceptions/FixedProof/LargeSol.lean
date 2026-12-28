module

public import FixedProof.LargeT.Labels
public import FixedProof.Ma.Bridge

@[expose] public section

open Finset

namespace FranklLarge

/-! ## Bridge to the omission form -/

open LargeK in
theorem frankl_card {n k i m : ℕ} (hk : k ≤ n) :
    (frankl k i (initial n m)).card = (LargeT.ball n (n - k) m i).card := by
  rw [LargeT.ball_fin]
  refine card_bij' (fun X _ => Xᶜ) (fun X _ => Xᶜ) (fun X hX => ?_) (fun S hS => ?_) (fun X _ => compl_compl X) fun X _ => compl_compl X
  · obtain ⟨-, h1, h2⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_univ _, by rw [card_compl, Fintype.card_fin, h1], ?_⟩
    rwa [show Xᶜ ∩ univ.filter (fun x : Fin n => x.val < m) = initial n m \ X by
      ext z; simp [initial, and_comm]]
  · obtain ⟨-, h1, h2⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨mem_univ _, by rw [card_compl, Fintype.card_fin, h1]; omega, ?_⟩
    rwa [show initial n m \ Sᶜ = S ∩ univ.filter (fun x : Fin n => x.val < m) by
      ext z; simp [initial, and_comm]]

theorem initial_card {n m : ℕ} (h : m ≤ n) : (initial n m).card = m := by
  rw [initial, ← card_map Fin.valEmbedding]
  have : (univ.filter fun x : Fin n => x.val < m).map Fin.valEmbedding = range m := by
    ext z; simp only [mem_map, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz; exact ⟨⟨z, by omega⟩, hz, rfl⟩
  rw [this, card_range]

theorem frankl_admissible {n r t k i : ℕ} {M : Finset (Fin n)} (hM : M.card = t + r * i) :
    Admissible r t k (frankl k i M) := by
  refine ⟨fun X hX => (mem_filter.mp hX).2.1, fun X hX => ?_⟩
  have h1 : M ⊆ (univ.filter fun x => ∀ j, x ∈ X j) ∪ univ.biUnion fun j => M \ X j := fun z hz => by
    by_cases h : ∀ j, z ∈ X j
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_sdiff.mpr ⟨hz, hj⟩⟩)
  have h2 : (univ.biUnion fun j => M \ X j).card ≤ r * i := by
    refine card_biUnion_le.trans ((sum_le_sum fun j _ => (mem_filter.mp (hX j)).2.2).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  omega

theorem best_attained {n r t k : ℕ} (ht : t ≤ n) :
    ∃ i, t + r * i ≤ n ∧ best r t k n = (frankl k i (initial n (t + r * i))).card := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_sup ((range (n + 1)).filter fun i => t + r * i ≤ n)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), by simpa using ht⟩⟩
    fun i => (frankl k i (initial n (t + r * i))).card
  exact ⟨i, (mem_filter.mp hi).2, h⟩

theorem le_best {n r t k i : ℕ} (hr : 1 ≤ r) (h : t + r * i ≤ n) :
    (frankl k i (initial n (t + r * i))).card ≤ best r t k n := by
  have : i ≤ r * i := Nat.le_mul_of_pos_left _ hr
  exact le_sup (f := fun i => (frankl k i (initial n (t + r * i))).card)
    (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)

open LargeK in
/-- the omission family has small unions -/
theorem union_bound {n r t k : ℕ} {F : Finset (Finset (Fin n))} (hF : Admissible r t k F) :
    UnionBound (n - t) (fun _ : Fin r => F.image compl) := by
  intro X hX
  have h1 : ∀ i, (X i)ᶜ ∈ F := fun i => by
    obtain ⟨Y, hY, h⟩ := mem_image.mp (hX i)
    rwa [← h, compl_compl]
  have h2 := hF.2 (fun i => (X i)ᶜ) h1
  have h3 : univ.biUnion X = (univ.filter fun x => ∀ j, x ∈ (X j)ᶜ)ᶜ := by ext z; simp
  rw [h3, card_compl, Fintype.card_fin]; omega

/-- the conclusion for one choice of the numbers -/
def Conclusion (r t n k : ℕ) : Prop :=
  (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
  ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
    F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F)

/-- it suffices that every admissible family with at least `best r t k n` members is a Frankl family -/
theorem conclusion_of {r t n k : ℕ} (hr : 1 ≤ r) (ht : t ≤ n)
    (h : ∀ F : Finset (Finset (Fin n)), Admissible r t k F → best r t k n ≤ F.card →
      ∃ (i : ℕ) (M : Finset (Fin n)), t + r * i ≤ n ∧ M.card = t + r * i ∧ F = frankl k i M ∧
        F.card = (frankl k i (initial n (t + r * i))).card) : Conclusion r t n k := by
  refine ⟨?_, fun F hF => ?_⟩
  · obtain ⟨i, hi, h1⟩ := best_attained (r := r) (k := k) ht
    exact ⟨_, frankl_admissible (initial_card hi), h1.symm⟩
  · have hle : F.card ≤ best r t k n := by
      by_contra hcon
      obtain ⟨i, M, h1, -, -, h2⟩ := h F hF (by omega)
      have := le_best (k := k) hr h1
      omega
    refine ⟨hle, fun he => ?_, fun he => ?_⟩
    · obtain ⟨i, M, -, h2, h3, -⟩ := h F hF he.ge
      exact ⟨i, M, h2, h3, he⟩
    · obtain ⟨_, _, _, _, h1⟩ := he; exact h1

theorem main {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ T : ℕ, ∀ t n k : ℕ, T ≤ t → η * n ≤ (k : ℝ) - t → η * n ≤ r * ((n : ℝ) - k) - n + t → Conclusion r t n k := by
  obtain ⟨c, hc, hpar⟩ := LargeT.exists_par hr hη
  obtain ⟨T, hT⟩ := LargeT.omission r hr hc
  refine ⟨T + 1, fun t n k ht h1 h2 => ?_⟩
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have e0 : 0 ≤ η * n := by positivity
  have htk : (t:ℝ) ≤ k := by linarith
  have hkn : (k:ℝ) ≤ n := by
    by_contra hcon; push Not at hcon
    have : 3 * ((k:ℝ) - n) ≤ r * (k - n) := mul_le_mul_of_nonneg_right hr' (by linarith)
    linarith
  have hkn' : k ≤ n := by exact_mod_cast hkn
  have htk' : t ≤ k := by exact_mod_cast htk
  have hd : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn'
  obtain ⟨ρ, a, b, w, P⟩ := hpar n t (n - k) (by omega) (by omega) (by rw [hd]; linarith) (by rw [hd]; linarith)
  refine conclusion_of (by omega) (by omega) fun F hF hbig => ?_
  have hcard : (F.image compl).card = F.card := card_image_of_injective _ compl_injective
  obtain ⟨K, k1, k2, V, hV, k3⟩ := hT n t (n - k) ρ a b w P (by omega) (F.image compl)
    (fun S hS => by
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
      rw [card_compl, Fintype.card_fin, hF.1 X hX])
    (union_bound hF) (fun K hK => by
      rw [← frankl_card hkn', hcard]; exact (le_best (by omega) hK).trans hbig)
  refine ⟨K, V, k1, hV, ?_, by rw [frankl_card hkn', ← k2, hcard]⟩
  ext X
  have e : V \ X = Xᶜ ∩ V := by ext z; simp [and_comm]
  constructor
  · intro hX
    have hXk := hF.1 X hX
    refine mem_filter.mpr ⟨mem_univ _, hXk, ?_⟩
    rw [e]
    exact (k3 Xᶜ (by rw [card_compl, Fintype.card_fin, hXk])).mp (mem_image_of_mem _ hX)
  · intro hX
    obtain ⟨-, hXk, h3⟩ := mem_filter.mp hX
    rw [e] at h3
    obtain ⟨Y, hY, h4⟩ := mem_image.mp ((k3 Xᶜ (by rw [card_compl, Fintype.card_fin, hXk])).mpr h3)
    rwa [← compl_injective h4]

/-! ## Statements -/

/-- **Large t.** For `r ≥ 3` and `η > 0` there is a `T` such that for all `t ≥ T` and all `n`, `k` with
`k - t ≥ η n` and `r (n - k) - n + t ≥ η n` (in the reals): an r-wise t-intersecting family of `k`-subsets of `[n]`
has at most `best r t k n` members, this is attained, and equality holds exactly for the Frankl families of
maximum size. -/
theorem large_t {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ T : ℕ, ∀ t n k : ℕ, T ≤ t → η * n ≤ (k : ℝ) - t → η * n ≤ r * ((n : ℝ) - k) - n + t →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  exact main hr hη

/-- **The range of Frankl's conjecture with a margin, above `2k = n + t`.** For `r ≥ 3` and `ε > 0` there is a `T`
such that for all `t ≥ T`, `n + t < 2k`, `k ≤ (1 - 1/r) n`, and `t ≥ ε n` or `k ≤ (1 - 1/r - ε) n`, the same
conclusion holds. -/
theorem large_t_conjecture_range {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t n k : ℕ, T ≤ t → n + t < 2 * k → r * k ≤ (r - 1) * n →
      (ε * n ≤ t ∨ (k : ℝ) ≤ (1 - 1 / r - ε) * n) →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  obtain ⟨T, hT⟩ := main hr (show 0 < min (1 / (r:ℝ)) ε by positivity)
  refine ⟨T, fun t n k ht h1 h2 h3 => hT t n k ht ?_ ?_⟩
  all_goals
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
    have g1 : (n:ℝ) + t ≤ 2 * k := by exact_mod_cast h1.le
    have g2 : (r:ℝ) * k ≤ (r - 1) * n := by
      have : ((r * k : ℕ) : ℝ) ≤ (((r - 1) * n : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this; exact this
  · have g3 : 1 / (r:ℝ) * n ≤ n - k := by rw [one_div_mul_eq_div, div_le_iff₀ hr0]; linarith
    have g4 : min (1 / (r:ℝ)) ε * n ≤ 1 / r * n := mul_le_mul_of_nonneg_right (min_le_left _ _) n0
    linarith
  · have g4 : min (1 / (r:ℝ)) ε * n ≤ ε * n := mul_le_mul_of_nonneg_right (min_le_right _ _) n0
    rcases h3 with h3 | h3
    · linarith
    · have g5 : (r:ℝ) * k ≤ r * ((1 - 1 / r - ε) * n) := mul_le_mul_of_nonneg_left h3 hr0.le
      have g6 : (r:ℝ) * ((1 - 1 / r - ε) * n) = r * n - n - r * (ε * n) := by field_simp
      have g7 : 0 ≤ ε * n := by positivity
      have g8 : 1 * (ε * n) ≤ r * (ε * n) := mul_le_mul_of_nonneg_right (by linarith) g7
      linarith

end FranklLarge
