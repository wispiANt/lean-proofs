module

public import StarProof.One.Equal
public import StarProof.LargeK.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! The common star for `t = 1` and `r ≥ 3`, for all `n ≤ r(n-k)` with `n - k ≥ 2`. For products of
different sizes this is Chang, Liu and Liu, arXiv:2607.21589v2, Theorem 1.8; here only equal `k`. -/
open Finset
namespace One
open StarProofLargeK UniformCross StarProofLastStretch
variable {n k r d : ℕ}

/-- complements, as sets of naturals -/
def co (G : Family n) (Q : Finset ℕ) : Prop := ∃ X ∈ G, Xᶜ.map Fin.valEmbedding = Q

theorem mem_co {G : Family n} {X : PointSet n} : co G (Xᶜ.map Fin.valEmbedding) ↔ X ∈ G :=
  ⟨fun ⟨_, hY, h⟩ => compl_injective (map_injective _ h) ▸ hY, fun h => ⟨X, h, rfl⟩⟩

theorem avg_co {G : Family n} (hkn : k ≤ n) (hG : ∀ X ∈ G, X.card = k) :
    avg (range n) (n-k) (ch (co G)) = (G.card : ℝ) / n.choose k := by
  classical
  unfold avg
  rw [card_range, Nat.choose_symm hkn]
  congr 1
  have h1 : ((range n).powersetCard (n-k)) = ((univ : PointSet n).powersetCard k).image
      (fun X => Xᶜ.map Fin.valEmbedding) := by
    ext Q
    simp only [mem_powersetCard, mem_image, subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at h1
      obtain ⟨Y, -, rfl⟩ := subset_map_iff.mp h1
      refine ⟨Yᶜ, ?_, by rw [compl_compl]⟩
      rw [card_map] at h2
      rw [card_compl, Fintype.card_fin, h2]; omega
    · rintro ⟨X, h1, rfl⟩
      refine ⟨?_, by rw [card_map, card_compl, Fintype.card_fin, h1]⟩
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ]; exact map_subset_map.mpr (subset_univ _)
  rw [h1, sum_image fun X _ Y _ h => compl_injective (map_injective _ h)]
  simp only [ch, mem_co]
  rw [sum_ite_mem, inter_eq_right.mpr fun X hX => mem_powersetCard.mpr ⟨subset_univ _, hG X hX⟩]
  simp

theorem star_one (hr : 3 ≤ r) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (hn : n ≤ r * (n-k))
    {F : Fin r → Family n} (hU : Uniform k F) (hF : CrossIntersecting 1 F) :
    ∏ i, (F i).card ≤ (n-1).choose (k-1) ^ r ∧ (∏ i, (F i).card = (n-1).choose (k-1) ^ r ↔
        ∃ T : Finset (Fin n), T.card = 1 ∧ ∀ i, F i = fullStar k T) := by
  have hback : (∃ T : PointSet n, T.card = 1 ∧ ∀ i, F i = fullStar k T) →
      ∏ i, (F i).card = (n-1).choose (k-1) ^ r := by
    rintro ⟨T, hT, h⟩
    simp [h, card_star (show T.card ≤ k by omega), hT]
  by_cases hne : ∀ i, (F i).Nonempty
  swap
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have h0 : ∏ i, (F i).card = 0 := prod_eq_zero (mem_univ i) (by rw [hi]; rfl)
    have h1 : 0 < (n-1).choose (k-1) ^ r := pow_pos (Nat.choose_pos (by omega)) _
    rw [h0]
    exact ⟨Nat.zero_le _, fun h => absurd h h1.ne, fun h => h0 ▸ hback h⟩
  have hC : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hμ := fun i => avg_co (G := F i) (show k ≤ n by omega) (hU i)
  have hS : ((n-1).choose (k-1) : ℝ) / n.choose k = 1 - ((n-k:ℕ):ℝ)/n := by
    have := star_succ (n := n) (k := k) (i := 0) (by omega) (by omega)
    simp only [zero_add, Nat.sub_zero, Nat.cast_zero, sub_zero] at this
    rw [Nat.cast_sub (by omega)]
    field_simp; linarith
  have hNC : NoCover n (n-k) (fun i => co (F i)) := by
    intro Y hY hcov
    choose X h1 h2 using fun i => (hY i).2.2
    have h3 := hF X h1
    obtain ⟨x, hx⟩ := card_pos.mp h3
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp (hcov (mem_range.mpr x.2))
    rw [← h2 i] at hi
    have : x ∈ (X i)ᶜ := (mem_map' Fin.valEmbedding).mp hi
    exact (mem_compl.mp this) ((mem_filter.mp hx).2 i)
  have hpos : ∀ i, 0 < avg (range n) (n-k) (ch (co (F i))) := fun i => by
    rw [hμ]; exact div_pos (by exact_mod_cast card_pos.mpr (hne i)) hC
  obtain ⟨h1, h2⟩ := log_bound (by omega) (by omega) hn hNC hpos
  have hp0 := q_pos (n := n) (e := n-k) (by omega)
  have lp := Real.log_neg hp0 (q_lt (n := n) (e := n-k) (by omega) (by omega))
  set p := 1 - ((n-k:ℕ):ℝ)/n
  have hlog : ∑ i, Real.log (avg (range n) (n-k) (ch (co (F i)))) / Real.log p =
      Real.log (∏ i, avg (range n) (n-k) (ch (co (F i)))) / Real.log p := by
    rw [← sum_div, Real.log_prod fun i _ => (hpos i).ne']
  rw [hlog] at h1 h2
  have hP := prod_pos fun i (_ : i ∈ (univ : Finset (Fin r))) => hpos i
  have hprod : ∏ i, avg (range n) (n-k) (ch (co (F i))) = (∏ i, ((F i).card : ℝ)) / (n.choose k : ℝ)^r := by
    simp only [hμ]; rw [prod_div_distrib]; simp
  have hpr : p^r = ((n-1).choose (k-1) : ℝ)^r / (n.choose k : ℝ)^r := by rw [← hS, div_pow]
  have h3 : ∏ i, avg (range n) (n-k) (ch (co (F i))) ≤ p^r := by
    rw [← Real.log_le_log_iff hP (by positivity), Real.log_pow]
    rwa [le_div_iff_of_neg lp] at h1
  have hbound : ∏ i, (F i).card ≤ (n-1).choose (k-1) ^ r := by
    rw [hprod, hpr] at h3
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp h3
  refine ⟨hbound, fun he => ?_, hback⟩
  have h4 : ∏ i, avg (range n) (n-k) (ch (co (F i))) = p^r := by
    rw [hprod, hpr]; congr 1; exact_mod_cast he
  have h5 := h2 (by rw [h4, Real.log_pow, mul_div_assoc, div_self lp.ne, mul_one])
  have h6 : ∀ i, avg (range n) (n-k) (ch (co (F i))) = p := fun i => by
    have := h5 i
    rw [div_eq_one_iff_eq lp.ne] at this
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos i)) (Set.mem_Ioi.mpr hp0) this
  obtain ⟨v, hv, h7⟩ := equal (by omega) (by omega) hr hn ⟨hNC, h6⟩
  refine ⟨{⟨v, hv⟩}, card_singleton _, fun i => ?_⟩
  ext X
  rw [mem_star, singleton_subset_iff]
  have key : ∀ X : PointSet n, X.card = k → (X ∈ F i ↔ (⟨v, hv⟩ : Fin n) ∈ X) := by
    intro X hX
    have := h7 i (Xᶜ.map Fin.valEmbedding) (by rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ]; exact map_subset_map.mpr (subset_univ _))
      (by rw [card_map, card_compl, Fintype.card_fin, hX])
    rw [mem_co] at this
    rw [this]
    have e : v ∈ Xᶜ.map Fin.valEmbedding ↔ (⟨v, hv⟩ : Fin n) ∈ Xᶜ :=
      mem_map' (a := (⟨v, hv⟩ : Fin n)) Fin.valEmbedding
    rw [e, mem_compl, not_not]
  exact ⟨fun h => ⟨hU i X h, (key X (hU i X h)).mp h⟩, fun h => (key X h.1).mpr h.2⟩

end One
