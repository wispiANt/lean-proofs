module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Joined.WindowMerge.PoolLaw

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Positions for two ordered lists. Each contains a common prefix of pair slots. -/
abbrev PoolPositions (K : ℕ) (I O : Type*) := (Fin K ⊕ I) ⊕ (Fin K ⊕ O)

/-- The selected labels in the reference ordering. -/
def referencePool {K : ℕ} {I O α : Type*} [Fintype I] [DecidableEq α]
    (p : PoolPositions K I O ≃ α) : Finset α :=
  Finset.univ.image (fun i : Fin K ⊕ I => p (Sum.inl i))

/-- Uniform reference expectation with an observable of the selected set. -/
def poolExpect {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α]
    [DecidableEq α] (f : Finset α → ℝ) :
    ((PoolPositions K I O ≃ α) → ℝ) →ₗ[ℝ] ℝ where
  toFun g := (∑ p, f (referencePool p) * g p) / Fintype.card (PoolPositions K I O ≃ α)
  map_add' g h := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (f _) c, ← Finset.mul_sum, mul_div_assoc]

/-- A pair factor, extended by zero beyond the common prefix. -/
def poolSlot {K : ℕ} {I O α : Type*} (v : α → ℝ) (j : ℕ)
    (p : PoolPositions K I O ≃ α) : ℝ :=
  if h : j < K then
    v (p (Sum.inl (Sum.inl ⟨j, h⟩))) - v (p (Sum.inr (Sum.inl ⟨j, h⟩))) else 0

def slotSet (K : ℕ) (s : Finset ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun j => j.val ∈ s)

theorem slotSet_map {K : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range K) :
    (slotSet K s).map ⟨Fin.val, Fin.val_injective⟩ = s := by
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp hi).2
  · intro hj
    exact Finset.mem_map.mpr ⟨⟨j, Finset.mem_range.mp (hs hj)⟩, by simp [slotSet, hj], rfl⟩

private def pairedRelabel {K : ℕ} {I O : Type*} (e : Equiv.Perm (Fin K)) :
    Equiv.Perm (PoolPositions K I O) :=
  Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl I)) (Equiv.sumCongr e (Equiv.refl O))

private theorem referencePool_relabel {K : ℕ} {I O α : Type*} [Fintype I] [DecidableEq α]
    (e : Equiv.Perm (Fin K)) (p : PoolPositions K I O ≃ α) :
    referencePool ((pairedRelabel e).trans p) = referencePool p := by
  ext a
  simp only [referencePool, Finset.mem_image, Finset.mem_univ, true_and, Equiv.trans_apply]
  change (∃ j, p (Sum.inl (Equiv.sumCongr e (Equiv.refl I) j)) = a) ↔ _
  exact ((Equiv.sumCongr e (Equiv.refl I)).surjective.exists (p := fun j => p (Sum.inl j) = a)).symm

private theorem product_slotSet {K : ℕ} {I O α : Type*}
    (v : α → ℝ) (p : PoolPositions K I O ≃ α) (s : Finset ℕ)
    (hs : s ⊆ Finset.range K) :
    (∏ j ∈ s, poolSlot v j p) =
      ∏ i ∈ slotSet K s, (v (p (Sum.inl (Sum.inl i))) - v (p (Sum.inr (Sum.inl i)))) := by
  calc
    _ = ∏ j ∈ (slotSet K s).map ⟨Fin.val, Fin.val_injective⟩, poolSlot v j p := by
      rw [slotSet_map hs]
    _ = _ := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      exact dite_eq_left i.isLt

/-- Reordering the marked positions in both lists preserves every test-weighted coefficient. -/
theorem pool_coeff_exchangeable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Fintype α] [DecidableEq α] (v : α → ℝ) (f : Finset α → ℝ)
    (s t : Finset ℕ) (hs : s ⊆ Finset.range K) (ht : t ⊆ Finset.range K)
    (h : s.card = t.card) :
    (poolExpect (K := K) (I := I) (O := O) f) (∏ j ∈ s, poolSlot v j) =
      (poolExpect (K := K) (I := I) (O := O) f) (∏ j ∈ t, poolSlot v j) := by
  classical
  have hcard : (slotSet K s).card = (slotSet K t).card := by
    rw [← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩), slotSet_map hs,
      ← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩), slotSet_map ht]
    exact h
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq _ _ hcard.symm
  let ep : (PoolPositions K I O ≃ α) ≃ (PoolPositions K I O ≃ α) :=
    Equiv.equivCongr (pairedRelabel e).symm (Equiv.refl α)
  change (∑ p : PoolPositions K I O ≃ α, f (referencePool p) * ((∏ j ∈ s, poolSlot v j) p)) /
      (Fintype.card (PoolPositions K I O ≃ α) : ℝ) =
    (∑ p : PoolPositions K I O ≃ α, f (referencePool p) * ((∏ j ∈ t, poolSlot v j) p)) /
      (Fintype.card (PoolPositions K I O ≃ α) : ℝ)
  congr 1
  refine Fintype.sum_equiv ep _ _ fun p => ?_
  have hep : ep p = (pairedRelabel e).trans p := by
    ext i
    rfl
  -- Reindex in the direction that puts the permuted factors on the marked set.
  rw [hep, referencePool_relabel]
  simp only [Finset.prod_apply]
  rw [product_slotSet v _ s hs, product_slotSet v _ t ht]
  congr 1
  rw [← he, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  rfl

/-- Test expectation for the tilted pool, with Poisson counts above twice the mean reset to zero. -/
def tiltedPoolExpect {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    (v : α → ℝ) (l t : ℝ) (f : Finset α → ℝ) : ℝ :=
  let E := poolExpect (K := K) (I := I) (O := O) f
  E 1 + ∑ n ∈ Finset.range (⌊l+l⌋₊ + 1), poissonMass l n *
    (E (∏ j ∈ Finset.range n, (1 + (t/l) • poolSlot v j)) - E 1)

private theorem poolExpect_abs_le_one {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) (g : (PoolPositions K I O ≃ α) → ℝ)
    (hf : ∀ u, |f u| ≤ 1) (hg : ∀ p, |g p| ≤ 1) :
    |poolExpect f g| ≤ 1 := by
  change |(∑ p, f (referencePool p) * g p) / (Fintype.card (PoolPositions K I O ≃ α) : ℝ)| ≤ 1
  rw [abs_div]
  have habs : |(Fintype.card (PoolPositions K I O ≃ α) : ℝ)| = (Fintype.card (PoolPositions K I O ≃ α) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [habs]
  by_cases hz : Fintype.card (PoolPositions K I O ≃ α) = 0
  · simp [hz]
  have hcard : (0 : ℝ) < Fintype.card (PoolPositions K I O ≃ α) := by
    exact_mod_cast Nat.pos_of_ne_zero hz
  apply (div_le_iff₀ hcard).2
  rw [one_mul]
  calc
    _ ≤ ∑ p, |f (referencePool p) * g p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : PoolPositions K I O ≃ α, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)).trans (by simpa using hg p)
    _ = _ := by simp

/-- The single-kind pool comparison of §12.1(b), for every bounded test of the selected labels.
The normalization `|v i - v j| ≤ 1` incorporates the original score range into `t`. -/
theorem tilted_pool_compare {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α] (v : α → ℝ)
    (l₁ l₂ t : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (ht : 0 ≤ t)
    (h₁ : t ≤ l₁/18) (h₂ : t ≤ l₂/18) (hK₁ : ⌊l₁+l₁⌋₊ < K) (hK₂ : ⌊l₂+l₂⌋₊ < K)
    (f : Finset α → ℝ) (hf : ∀ u, |f u| ≤ 1) (hv : ∀ i j, |v i - v j| ≤ 1) :
    |tiltedPoolExpect (K := K) (I := I) (O := O) v l₁ t f -
      tiltedPoolExpect (K := K) (I := I) (O := O) v l₂ t f| ≤
      Real.exp (-l₁/12) + Real.exp (-l₂/12) := by
  let E := poolExpect (K := K) (I := I) (O := O) f
  let g (k : ℕ) := E (∏ j ∈ Finset.range k, poolSlot v j)
  have he (s : Finset ℕ) (hs : s ⊆ Finset.range K) : E (∏ j ∈ s, poolSlot v j) = g s.card := by
    have hcard := Finset.card_le_card hs
    rw [Finset.card_range] at hcard
    exact pool_coeff_exchangeable v f s (Finset.range s.card) hs
      (Finset.range_subset_range.mpr hcard) (Finset.card_range _).symm
  have hg (k : ℕ) : |g k| ≤ 1 := by
    apply poolExpect_abs_le_one _ _ hf
    intro p
    rw [Finset.prod_apply, Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro j _
    unfold poolSlot
    split
    · exact hv _ _
    · simp
  have h (l : ℝ) (hl : 0 < l) (hK : ⌊l+l⌋₊ < K) :
      tiltedPoolExpect (K := K) (I := I) (O := O) v l t f =
        truncatedPoissonSeries l t K g := by
    simpa only [two_mul, tiltedPoolExpect] using
      (exchangeable_poisson_expectation E (poolSlot v) l t hl K
        (by simpa only [two_mul] using hK) g he)
  rw [h l₁ hl₁ hK₁, h l₂ hl₂ hK₂]
  exact poisson_pool_series_compare l₁ l₂ t ht h₁ h₂ K g hg

def pairSwap {K : ℕ} {I O : Type*} [DecidableEq I] [DecidableEq O] (j : Fin K) :
    Equiv.Perm (PoolPositions K I O) :=
  Equiv.swap (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j))

theorem pairSwap_slot {K : ℕ} {I O α : Type*} [DecidableEq I] [DecidableEq O]
    (v : α → ℝ) (p : PoolPositions K I O ≃ α) (j : Fin K) (i : ℕ) :
    poolSlot v i ((pairSwap j).trans p) = if i = j.val then -poolSlot v i p else poolSlot v i p := by
  by_cases hi : i < K
  · by_cases hij : i = j.val
    · subst i
      simp [poolSlot, j.isLt, pairSwap, neg_sub]
    · have hne : (⟨i, hi⟩ : Fin K) ≠ j := fun h => hij (congrArg Fin.val h)
      simp [poolSlot, hi, hij, pairSwap, Equiv.swap_apply_of_ne_of_ne, hne]
  · have hij : i ≠ j.val := fun h => hi (h ▸ j.isLt)
    simp [poolSlot, hi, hij]

private theorem pool_coeff_cancel {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    (v : α → ℝ) (s : Finset ℕ) (hs : s ⊆ Finset.range K) (hne : s.Nonempty) :
    poolExpect (K := K) (I := I) (O := O) (fun _ : Finset α => 1)
      (∏ j ∈ s, poolSlot v j) = 0 := by
  obtain ⟨j, hj⟩ := hne
  let jf : Fin K := ⟨j, Finset.mem_range.mp (hs hj)⟩
  let E := PoolPositions K I O ≃ α
  let e : E ≃ E := Equiv.equivCongr (pairSwap jf).symm (Equiv.refl α)
  let term (p : E) := ∏ i ∈ s, poolSlot v i p
  have hneg (p : E) : term (e p) = -term p := by
    have he : e p = (pairSwap jf).trans p := by ext i; rfl
    have hrest : (∏ i ∈ s.erase j, poolSlot v i (e p)) =
        ∏ i ∈ s.erase j, poolSlot v i p := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [he, pairSwap_slot, jf, (Finset.mem_erase.mp hi).1, ite_false]
    have htop : poolSlot v j (e p) = -poolSlot v j p := by
      simp [he, pairSwap_slot, jf]
    dsimp [term]
    rw [← Finset.prod_erase_mul _ _ hj, ← Finset.prod_erase_mul _ _ hj, hrest, htop, mul_neg]
  have hz : ∑ p, term p = 0 := by
    have hsum : ∑ p, term p = ∑ p, -term p :=
      Fintype.sum_equiv e term (fun p => -term p) fun p => by rw [hneg, neg_neg]
    rw [Finset.sum_neg_distrib] at hsum
    linarith
  change (∑ p : E, (1 : ℝ) * (∏ j ∈ s, poolSlot v j) p) / (Fintype.card E : ℝ) = 0
  simp only [one_mul, Finset.prod_apply]
  change (∑ p, term p) / _ = 0
  rw [hz, zero_div]

/-- The finite reference density at a fixed admissible count has total mass one. -/
theorem tilted_pool_density_mass {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (v : α → ℝ) (c : ℝ) (n : ℕ) (hn : n ≤ K) :
    poolExpect (K := K) (I := I) (O := O) (fun _ : Finset α => 1)
      (∏ j ∈ Finset.range n, (1 + c • poolSlot v j)) = 1 := by
  let E := poolExpect (K := K) (I := I) (O := O) (fun _ : Finset α => 1)
  have hmass : E 1 = 1 := by
    change (∑ p : PoolPositions K I O ≃ α, (1 : ℝ) * (1 : ℝ)) /
      (Fintype.card (PoolPositions K I O ≃ α) : ℝ) = 1
    simp
  let g (k : ℕ) : ℝ := if k = 0 then 1 else 0
  have hex (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
      E (∏ j ∈ s, c • poolSlot v j) = g s.card := by
    by_cases h0 : s = ∅
    · subst s
      simpa [g] using hmass
    · have hprod : (∏ j ∈ s, c • poolSlot v j) = c^s.card • (∏ j ∈ s, poolSlot v j (I := I) (O := O) (K := K)) := by
        ext p
        simp only [Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
      have hcancel := pool_coeff_cancel (K := K) (I := I) (O := O) v s
        (hs.trans (Finset.range_subset_range.mpr hn)) (Finset.nonempty_iff_ne_empty.mpr h0)
      rw [hprod, map_smul]
      change E _ = 0 at hcancel
      rw [hcancel, smul_zero]
      simp [g, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h0)]
  change E _ = _
  rw [exchangeable_product_expectation E _ n g hex]
  rw [Finset.sum_eq_single 0]
  · simp [g]
  · intro k _ hk
    simp [g, hk]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

/-- The reset Poisson mixture of the finite reference densities has total mass one. -/
theorem tilted_pool_mass {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (v : α → ℝ) (l t : ℝ) (hK : ⌊l+l⌋₊ ≤ K) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t (fun _ => 1) = 1 := by
  unfold tiltedPoolExpect
  dsimp only
  have hE : (poolExpect (K := K) (I := I) (O := O) (fun _ : Finset α => 1)) 1 = 1 := by
    simpa using tilted_pool_density_mass v (t/l) 0 (Nat.zero_le K)
  rw [hE]
  have hs : (∑ n ∈ Finset.range (⌊l+l⌋₊ + 1), poissonMass l n *
      ((poolExpect (K := K) (I := I) (O := O) (fun _ : Finset α => 1))
      (∏ j ∈ Finset.range n, (1 + (t/l) • poolSlot v j)) - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [tilted_pool_density_mass v (t/l) n ((Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans hK),
      sub_self, mul_zero]
  rw [hs, add_zero]

/-- A bounded tilt gives nonnegative mass to every nonnegative test. -/
theorem tilted_pool_nonneg {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    (v : α → ℝ) (l t : ℝ) (hl : 0 ≤ l) (ht : |t| ≤ l)
    (f : Finset α → ℝ) (hf : ∀ u, 0 ≤ f u) (hv : ∀ i j, |v i - v j| ≤ 1) :
    0 ≤ tiltedPoolExpect (K := K) (I := I) (O := O) v l t f := by
  let E := poolExpect (K := K) (I := I) (O := O) f
  let density (n : ℕ) := ∏ j ∈ Finset.range n, (1 + (t/l) • poolSlot (K := K) (I := I) (O := O) v j)
  let P := ∑ n ∈ Finset.range (⌊l+l⌋₊ + 1), poissonMass l n
  have hE (g : (PoolPositions K I O ≃ α) → ℝ) (hg : ∀ p, 0 ≤ g p) : 0 ≤ E g :=
    div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg p)) (Nat.cast_nonneg _)
  have hm (n : ℕ) : 0 ≤ poissonMass l n := by unfold poissonMass; positivity
  have hP : P ≤ 1 := by
    have hp := poisson_surviving_mass l hl 0
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero, two_mul] at hp
    have htail := (poisson_shifted_tail l hl 0).1
    simp only [Nat.cast_zero, add_zero, two_mul] at htail
    change P = _ at hp
    linarith
  have hc : |t/l| ≤ 1 := by
    rcases eq_or_lt_of_le hl with h | h
    · simp [← h]
    · rw [abs_div, abs_of_nonneg h.le, div_le_iff₀ h, one_mul]
      exact ht
  have hD (n : ℕ) (p : PoolPositions K I O ≃ α) : 0 ≤ density n p := by
    simp only [density, Finset.prod_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.prod_nonneg
    intro j _
    have hj : |poolSlot v j p| ≤ 1 := by
      unfold poolSlot
      split
      · exact hv _ _
      · simp
    have hd := (mul_le_mul_of_nonneg_right hc (abs_nonneg (poolSlot v j p))).trans (by simpa using hj)
    rw [← abs_mul] at hd
    linarith [(abs_le.mp hd).1]
  change 0 ≤ E 1 + ∑ n ∈ Finset.range (⌊l+l⌋₊ + 1), poissonMass l n * (E (density n) - E 1)
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change 0 ≤ E 1 + ((∑ n ∈ Finset.range (⌊l+l⌋₊ + 1), poissonMass l n * E (density n)) - P * E 1)
  have he0 := hE 1 (fun _ => zero_le_one)
  have hs0 := Finset.sum_nonneg (s := Finset.range (⌊l+l⌋₊ + 1))
    (fun n _ => mul_nonneg (hm n) (hE (density n) (hD n)))
  nlinarith [mul_nonneg (sub_nonneg.mpr hP) he0]

end

end WindowMerge
