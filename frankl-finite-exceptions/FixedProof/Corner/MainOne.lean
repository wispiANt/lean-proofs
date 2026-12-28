module

public import FixedProof.Corner.MainThm
public import FixedProof.LargeSol

@[expose] public section

/-! Theorem 1′ on `Fin n`, and the corner theorem for one family. -/
open Finset

namespace FranklLarge

/-- nonempty families of `d`-subsets of `[n]`, every union of one member from each has at most `n - t` points -/
def Feasible {n : ℕ} (r d t : ℕ) (D : Fin r → Finset (Finset (Fin n))) : Prop :=
  (∀ i, (D i).Nonempty ∧ ∀ A ∈ D i, A.card = d) ∧
  ∀ A : Fin r → Finset (Fin n), (∀ i, A i ∈ D i) → (univ.biUnion A).card + t ≤ n

/-- the product of the sizes is maximal -/
def IsMaxTuple {n : ℕ} (r d t : ℕ) (D : Fin r → Finset (Finset (Fin n))) : Prop :=
  Feasible r d t D ∧ ∀ E : Fin r → Finset (Finset (Fin n)), Feasible r d t E → ∏ i, (E i).card ≤ ∏ i, (D i).card

/-- all `d`-sets with at most `K` points in `M` -/
def omitted {n : ℕ} (d K : ℕ) (M : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun A => A.card = d ∧ (A ∩ M).card ≤ K

/-- `h = (r d - n + 2 t) / (r n)`, the size of the drift -/
noncomputable def drift (r n d t : ℕ) : ℝ := ((r * d : ℝ) - n + 2 * t) / (r * n)

/-- `σ = h + (log t / (t h))^(1/2)`, the smallness parameter -/
noncomputable def small (r n d t : ℕ) : ℝ := drift r n d t + √(Real.log t / (t * drift r n d t))

end FranklLarge

namespace Corner
open FranklLarge
variable {r n d t k K : ℕ}

theorem feasible_iff {D : Fin r → Finset (Finset (Fin n))} (ht : t ≤ n) :
    Feasible r d t D ↔ (∀ i, ∀ S ∈ D i, S.card = d) ∧ LargeK.UnionBound (n - t) D ∧ ∀ i, (D i).Nonempty := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (h1 i).2, fun X hX => by have := h2 X hX; omega, fun i => (h1 i).1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => ⟨h3 i, h1 i⟩, fun X hX => by have : (univ.biUnion X).card ≤ n - t := h2 X hX; omega⟩

theorem families (hr : 3 ≤ r) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ n d t : ℕ, 3 ≤ t → d ≤ n → n ≤ r * d → small r n d t ≤ σ₀ →
      ∀ D : Fin r → Finset (Finset (Fin n)), IsMaxTuple r d t D →
        ∃ (K : ℕ) (M : Finset (Fin n)), M.card = t + r * K ∧ ∀ i, D i = omitted d K M := by
  obtain ⟨σ₀, h0, h⟩ := corner_core r hr
  refine ⟨σ₀, h0, fun n d t ht hdn hnd hσ D ⟨hD, hmax⟩ => ?_⟩
  have htn : t ≤ n := by
    choose A hA using fun i => (hD.1 i).1
    have := hD.2 A hA; omega
  obtain ⟨h1, h2, h3⟩ := (feasible_iff htn).mp hD
  obtain ⟨K, M, hM, hK⟩ := h n d t ht htn hdn hnd hσ D h1 h2 h3 fun E' e1 e2 e3 => hmax E' ((feasible_iff htn).mpr ⟨e1, e2, e3⟩)
  refine ⟨K, M, hM, fun i => ?_⟩
  ext S
  constructor
  · intro hS
    exact mem_filter.mpr ⟨mem_univ _, h1 i S hS, (hK i S (h1 i S hS)).mp hS⟩
  · intro hS
    obtain ⟨-, s1, s2⟩ := mem_filter.mp hS
    exact (hK i S s1).mpr s2

/-- the omitted sets of a Frankl family -/
theorem omitted_compl (hk : k ≤ n) (M : Finset (Fin n)) : (frankl k K M).image compl = omitted (n - k) K M := by
  ext S
  have e : M \ Sᶜ = S ∩ M := by ext z; simp [and_comm]
  have hS := card_le_univ S
  rw [Fintype.card_fin] at hS
  constructor
  · intro h
    obtain ⟨X, hX, rfl⟩ := mem_image.mp h
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_univ _, by rw [card_compl, Fintype.card_fin, h1], ?_⟩
    rwa [← e, compl_compl]
  · intro h
    obtain ⟨-, h1, h2⟩ := mem_filter.mp h
    refine mem_image.mpr ⟨Sᶜ, mem_filter.mpr ⟨mem_univ _, by rw [card_compl, Fintype.card_fin, h1]; omega, by rwa [e]⟩, compl_compl S⟩

/-- the size of a Frankl family depends on the size of `M` only -/
theorem frankl_size (M : Finset (Fin n)) : (frankl k K M).card = (frankl k K (initial n M.card)).card := by
  have hM := card_le_univ M
  rw [Fintype.card_fin] at hM
  have hc : (initial n M.card).card = M.card := initial_card hM
  let e : {x // x ∈ M} ≃ {x // x ∈ initial n M.card} := Finset.equivOfCardEq hc.symm
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  have hσ : M.map σ.toEmbedding = initial n M.card := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, hc])
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact e.extendSubtype_mem x hx
  rw [← card_image_of_injective (frankl k K M) (map_injective σ.toEmbedding)]
  congr 1
  ext Y
  constructor
  · intro h
    obtain ⟨X, hX, rfl⟩ := mem_image.mp h
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_univ _, by rw [card_map, h1], by rwa [← hσ, ← Finset.map_sdiff, card_map]⟩
  · intro h
    obtain ⟨-, h1, h2⟩ := mem_filter.mp h
    have e1 : (Y.map σ.symm.toEmbedding).map σ.toEmbedding = Y := by
      rw [map_map]; ext z; simp
    refine mem_image.mpr ⟨Y.map σ.symm.toEmbedding, mem_filter.mpr ⟨mem_univ _, by rw [card_map, h1], ?_⟩, e1⟩
    rwa [← hσ, ← e1, ← Finset.map_sdiff, card_map] at h2

/-- Theorem 1′ gives the statement for one family, by `r` copies -/
theorem one_of_families (hr : 3 ≤ r) (htk : t ≤ k) (hk : k ≤ n)
    (h : ∀ D : Fin r → Finset (Finset (Fin n)), IsMaxTuple r (n - k) t D →
      ∃ (K : ℕ) (M : Finset (Fin n)), M.card = t + r * K ∧ ∀ i, D i = omitted (n - k) K M) : Conclusion r t n k := by
  classical
  have htn : t ≤ n := htk.trans hk
  let i₀ : Fin r := ⟨0, by omega⟩
  have hprod : ∀ {F : Finset (Finset (Fin n))}, ∏ _i : Fin r, F.card = F.card ^ r := by simp
  have hfr : ∀ (K : ℕ) (M : Finset (Fin n)), (omitted (n - k) K M).card = (frankl k K M).card := fun K M => by
    rw [← omitted_compl hk, card_image_of_injective _ compl_injective]
  have copies : ∀ F : Finset (Finset (Fin n)), Admissible r t k F → F.Nonempty → Feasible r (n - k) t fun _ : Fin r => F.image compl :=
    fun F hF hne => (feasible_iff htn).mpr ⟨fun _ S hS => by
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
      rw [card_compl, Fintype.card_fin, hF.1 X hX], union_bound hF, fun _ => hne.image _⟩
  -- the best family is not empty
  have hb : 1 ≤ best r t k n := by
    have h0 : t + r * 0 ≤ n := by omega
    refine le_trans ?_ (le_best (k := k) (by omega) h0)
    have h1 : (initial n (t + r * 0)).card ≤ k := by rw [initial_card h0]; omega
    obtain ⟨X, hX, -, hXk⟩ := exists_subsuperset_card_eq (subset_univ (initial n (t + r * 0))) h1 (by rwa [card_univ, Fintype.card_fin])
    exact card_pos.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, hXk, by rw [sdiff_eq_empty_iff_subset.mpr hX]; simp⟩⟩
  -- a maximal tuple
  have hex : ∃ D : Fin r → Finset (Finset (Fin n)), IsMaxTuple r (n - k) t D := by
    have hf : (univ.filter fun D : Fin r → Finset (Finset (Fin n)) => Feasible r (n - k) t D).Nonempty := by
      obtain ⟨i, hi, h1⟩ := best_attained (r := r) (k := k) htn
      exact ⟨_, mem_filter.mpr ⟨mem_univ _, copies _ (frankl_admissible (initial_card hi)) (card_pos.mp (by omega))⟩⟩
    obtain ⟨D, hD, hm⟩ := exists_max_image _ (fun D => ∏ i, (D i).card) hf
    exact ⟨D, (mem_filter.mp hD).2, fun E hE => hm E (mem_filter.mpr ⟨mem_univ _, hE⟩)⟩
  obtain ⟨D, hD⟩ := hex
  have hDb : ∏ i, (D i).card ≤ best r t k n ^ r := by
    obtain ⟨K, M, hM, hK⟩ := h D hD
    have hMn := card_le_univ M
    rw [Fintype.card_fin, hM] at hMn
    simp only [hK]
    rw [hprod, hfr, frankl_size, hM]
    exact Nat.pow_le_pow_left (le_best (by omega) hMn) r
  refine conclusion_of (by omega) htn fun F hF hbig => ?_
  have hne : F.Nonempty := card_pos.mp (by omega)
  have hmax : IsMaxTuple r (n - k) t fun _ : Fin r => F.image compl := by
    refine ⟨copies F hF hne, fun E hE => (hD.2 E hE).trans (hDb.trans ?_)⟩
    rw [hprod, card_image_of_injective _ compl_injective]
    exact Nat.pow_le_pow_left hbig r
  obtain ⟨K, M, hM, hK⟩ := h _ hmax
  have hMn := card_le_univ M
  rw [Fintype.card_fin, hM] at hMn
  have hFM : F = frankl k K M := image_injective compl_injective ((hK i₀).trans (omitted_compl hk M).symm)
  exact ⟨K, M, hMn, hM, hFM, by rw [hFM, frankl_size, hM]⟩

theorem one_family (hr : 3 ≤ r) :
    ∃ C : ℝ, ∀ t n k : ℕ, C ≤ t → n + t < 2 * k → r * k ≤ (r - 1) * n →
      C * n * Real.log t ≤ t * (r * ((n : ℝ) - k) - n + 2 * t) → Conclusion r t n k := by
  obtain ⟨σ₀, h0, hfam⟩ := families hr
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  obtain ⟨T, hT⟩ := large_t_conjecture_range hr (show 0 < min (σ₀ / 4) (r * σ₀ / 8) by positivity)
  refine ⟨max (max 3 T) (4 * r / σ₀ ^ 2), fun t n k hC h1 h2 h3 => ?_⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = max (max 3 (T:ℝ)) (4 * r / σ₀ ^ 2) := ⟨_, rfl⟩
  rw [← hCd] at hC h3
  have c1 : 3 ≤ C := hCd ▸ (le_max_left _ _).trans (le_max_left _ _)
  have c2 : (T:ℝ) ≤ C := hCd ▸ (le_max_right _ _).trans (le_max_left _ _)
  have c3 : 4 * r / σ₀ ^ 2 ≤ C := hCd ▸ le_max_right _ _
  have ht3 : 3 ≤ t := by exact_mod_cast c1.trans hC
  have htT : T ≤ t := by exact_mod_cast c2.trans hC
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2' : (r:ℝ) * k ≤ (r - 1) * n := by rw [← hr1]; exact_mod_cast h2
  have hkn : k ≤ n := by
    have h4 : (r - 1) * n ≤ r * n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact Nat.le_of_mul_le_mul_left (h2.trans h4) (by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hd : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn
  obtain ⟨h, hh⟩ : ∃ h, h = drift r n (n - k) t := ⟨_, rfl⟩
  have hhe : r * n * h = r * ((n:ℝ) - k) - n + 2 * t := by rw [hh, drift, hd]; field_simp
  have hlog : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  rw [← hhe] at h3
  have hC0 : 0 < C := by linarith
  have hh0 : 0 < h := by
    have h4 : 0 < t * (r * n * h) := lt_of_lt_of_le (by positivity) h3
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h4 ht0.le) (by positivity)
  by_cases hs : h ≤ σ₀ / 2
  · refine one_of_families hr (by omega) hkn (hfam n (n - k) t ht3 (Nat.sub_le _ _) ?_ ?_)
    · have : (n:ℝ) ≤ r * ((n - k : ℕ) : ℝ) := by rw [hd]; linarith
      exact_mod_cast this
    · unfold small
      rw [← hh]
      have h5 : √(Real.log t / (t * h)) ≤ σ₀ / 2 := by
        rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
        have h6 : C * Real.log t ≤ r * (t * h) := by
          refine le_of_mul_le_mul_left ?_ hn0
          linarith
        rw [div_le_iff₀ (by positivity)] at c3
        have h7 := mul_le_mul_of_nonneg_right c3 hlog.le
        have h8 := mul_le_mul_of_nonneg_right h6 (sq_nonneg σ₀)
        refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (r:ℝ) by positivity)
        linarith
      linarith
  · push Not at hs
    refine hT t n k htT h1 h2 ?_
    have h4 : r * n * (σ₀ / 2) < r * ((n:ℝ) - k) - n + 2 * t := by rw [← hhe]; gcongr
    by_cases h5 : r * n * (σ₀ / 2) ≤ 4 * t
    · left
      have := mul_le_mul_of_nonneg_right (min_le_right (σ₀ / 4) (r * σ₀ / 8)) hn0.le
      linarith
    · right
      push Not at h5
      have h6 := mul_le_mul_of_nonneg_right (min_le_left (σ₀ / 4) (r * σ₀ / 8)) hn0.le
      refine le_of_mul_le_mul_left ?_ hr0
      have h7 : (r:ℝ) * ((1 - 1 / r - min (σ₀ / 4) (r * σ₀ / 8)) * n) = r * n - n - r * (min (σ₀ / 4) (r * σ₀ / 8) * n) := by field_simp
      rw [h7]
      have h8 := mul_le_mul_of_nonneg_left h6 hr0.le
      linarith

/-- with Ma's Theorem 1.2 below `n + t + r - 2` -/
theorem one_family_full (hr : 3 ≤ r) :
    ∃ C : ℝ, ∀ t n k : ℕ, C ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      C * n * Real.log t ≤ t * (r * ((n : ℝ) - k) - n + 2 * t) → Conclusion r t n k := by
  obtain ⟨C, hC⟩ := one_family hr
  refine ⟨max C 1, fun t n k ht htk hk h => ?_⟩
  have ht1 : 1 ≤ t := by exact_mod_cast (le_max_right _ _).trans ht
  by_cases h2 : n + t < 2 * k
  · refine hC t n k ((le_max_left _ _).trans ht) h2 hk (le_trans ?_ h)
    have : 0 ≤ Real.log t := Real.log_natCast_nonneg t
    gcongr
    exact le_max_left _ _
  · exact Ma.theorem_12 hr ht1 htk hk (by omega)

end Corner
