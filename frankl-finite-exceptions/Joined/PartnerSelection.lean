module

public import Joined.PartnerReflection
public import Joined.RankProduct
public import Joined.WitnessCrossing

@[expose] public section

open Finset Window

namespace WindowRanks

private noncomputable def productPartnerEquiv {a : Parameters} (b : Split a)
    (q k l : ℕ) (hm : b.m ≤ a.n) (hkl : k + l = a.d) :
    (PartnerRows b.m k q × PartnerRows b.N l q) ≃
      (Fin q → ↥(b.rank ((k : ℤ) - b.K))) where
  toFun X i := (rankProductEquiv b k l hm hkl).symm (X.1 i, X.2 i)
  invFun Y := (fun i => (rankProductEquiv b k l hm hkl (Y i)).1,
    fun i => (rankProductEquiv b k l hm hkl (Y i)).2)
  left_inv X := by
    ext i <;> simp
  right_inv Y := by
    funext i
    simp

private noncomputable def allAcceptedEquiv {a : Parameters} (b : Split a) (D : Family a.n)
    (q k l : ℕ) (hm : b.m ≤ a.n) (hkl : k + l = a.d) :
    ↥((univ : Finset (PartnerRows b.m k q × PartnerRows b.N l q)).filter
      (fun X => ∀ i, (productPartnerEquiv b q k l hm hkl X i).val ∈ D)) ≃
      (Fin q → ↥(b.rank ((k : ℤ) - b.K) ∩ D)) where
  toFun X i := ⟨(productPartnerEquiv b q k l hm hkl X.val i).val,
    mem_inter.mpr ⟨(productPartnerEquiv b q k l hm hkl X.val i).property,
      (mem_filter.mp X.property).2 i⟩⟩
  invFun Y := ⟨(productPartnerEquiv b q k l hm hkl).symm
      (fun i => ⟨(Y i).val, (mem_inter.mp (Y i).property).1⟩),
    mem_filter.mpr ⟨mem_univ _, fun i => by
      simpa using (mem_inter.mp (Y i).property).2⟩⟩
  left_inv X := by
    apply Subtype.ext
    change (productPartnerEquiv b q k l hm hkl).symm
      (productPartnerEquiv b q k l hm hkl X.val) = X.val
    exact Equiv.symm_apply_apply _ _
  right_inv Y := by
    funext i
    apply Subtype.ext
    simp

/-- Accepted partners can be selected when the all-acceptance
probability exceeds the two bridge failure probabilities.
The two one-sided envelopes use the favorable sign of the change
from the actual partner rate to the central rate. -/
theorem select_accepted_partners_of_probability {a : Parameters} (b : Split a) (D : Family a.n)
    (q s' : ℕ) (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hs : s' ≤ b.K)
    (hk : b.K - s' ≤ b.m) (hl : b.g + s' ≤ b.N)
    (hm₀ : 0 < b.m) (hN₀ : 0 < b.N)
    (hboundI : (q : ℝ) * ((b.K - s' : ℕ) : ℝ) / b.m ≤ 2)
    (hboundO : (q : ℝ) * ((b.g + s' : ℕ) : ℝ) / b.N ≤ 2)
    (A slope : ℝ) (hA : 0 ≤ A) (hslope : 0 < slope) (hslope' : slope ≤ 1)
    (hprob : 8 * Real.exp (-(slope * A / 32)) < (b.p D (-(s' : ℤ)))^q) :
    ∃ B : Fin q → Row a.n, (∀ i, B i ∈ b.rank (-(s' : ℤ)) ∧ B i ∈ D) ∧
      (∀ y ≤ b.m, prefixTotal B b.m - prefixTotal B (b.m - y) -
        (q : ℝ) * b.a * y ≤ A + slope * y) ∧
      (∀ y ≤ b.N, -(A + slope * y) ≤
        prefixTotal B (b.m + y) - prefixTotal B b.m - (q : ℝ) * b.e * y) := by
  classical
  let k := b.K - s'
  let l := b.g + s'
  have hkl : k + l = a.d := by dsimp [k, l, Split.g]; omega
  have hoff : (k : ℤ) - b.K = -(s' : ℤ) := by dsimp [k]; omega
  let e := productPartnerEquiv b q k l hm hkl
  let Ω := PartnerRows b.m k q × PartnerRows b.N l q
  let W := (univ : Finset Ω).filter fun X => ∀ i, (e X i).val ∈ D
  let BadI := (univ : Finset (PartnerRows b.m k q)).filter (fun X => ∃ y ≤ b.m,
    A + slope * min y (b.m - y) ≤
      |partnerColumnCount X y - ((q : ℝ) * k / b.m) * y|)
  let BadO := (univ : Finset (PartnerRows b.N l q)).filter (fun X => ∃ y ≤ b.N,
    A + slope * min y (b.N - y) ≤
      |partnerColumnCount X y - ((q : ℝ) * l / b.N) * y|)
  let Bad : Finset Ω := (BadI ×ˢ univ) ∪ (univ ×ˢ BadO)
  let R := b.rank ((k : ℤ) - b.K)
  have hW : W.card = (R ∩ D).card ^ q := by
    have h := Fintype.card_congr (allAcceptedEquiv b D q k l hm hkl)
    simpa only [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, card_univ,
      Fintype.card_fin, R, W, e] using h
  have hΩ : Fintype.card Ω = R.card ^ q := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_pi, Finset.prod_const, card_univ, Fintype.card_fin,
      Fintype.card_coe, R] using h
  have hR : 0 < R.card := by
    have heq : R = Last.slice a.n b.m a.d k := by
      unfold R
      ext X
      rw [Split.rank, mem_filter, Window.mem_slice, Last.mem_slice]
      change X.card = a.d ∧ (prefixCount b.m X : ℤ) - b.K = k - b.K ↔
        X.card = a.d ∧ prefixCount b.m X = k
      omega
    rw [heq, Last.card_slice hm (by omega), show a.d - k = l by omega]
    exact Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos hl)
  have hBad :
      (Bad.card : ℝ) ≤ 8 * (Fintype.card Ω : ℝ) * Real.exp (-(slope * A / 32)) := by
    have hi := partner_bridge_crossing b.m k q hm₀ hboundI A slope hA hslope hslope'
    have ho := partner_bridge_crossing b.N l q hN₀ hboundO A slope hA hslope hslope'
    have hcard := card_union_le (BadI ×ˢ (univ : Finset (PartnerRows b.N l q)))
      ((univ : Finset (PartnerRows b.m k q)) ×ˢ BadO)
    rw [card_product, card_product, card_univ, card_univ] at hcard
    have hcard' : (Bad.card : ℝ) ≤ (BadI.card : ℝ) * Fintype.card (PartnerRows b.N l q) +
        (Fintype.card (PartnerRows b.m k q) : ℝ) * BadO.card := by exact_mod_cast hcard
    change (BadI.card : ℝ) ≤ _ at hi
    change (BadO.card : ℝ) ≤ _ at ho
    have hi' := mul_le_mul_of_nonneg_right hi
      (show (0 : ℝ) ≤ Fintype.card (PartnerRows b.N l q) by positivity)
    have ho' := mul_le_mul_of_nonneg_left ho
      (show (0 : ℝ) ≤ Fintype.card (PartnerRows b.m k q) by positivity)
    unfold Ω
    rw [Fintype.card_prod, Nat.cast_mul]
    linarith only [hcard', hi', ho']
  have hlt : Bad.card < W.card := by
    have hr : (0 : ℝ) < (R.card : ℝ)^q := pow_pos (by exact_mod_cast hR) _
    rw [← hoff, Split.p, div_pow] at hprob
    change 8 * Real.exp (-(slope * A / 32)) < ((R ∩ D).card : ℝ)^q / (R.card : ℝ)^q at hprob
    have hh := (lt_div_iff₀ hr).mp hprob
    rw [hΩ, Nat.cast_pow] at hBad
    have hl : (Bad.card : ℝ) < (W.card : ℝ) := by
      rw [hW, Nat.cast_pow]
      linarith only [hBad, hh]
    exact_mod_cast hl
  have hn : ¬ W ⊆ Bad := fun h => (not_le_of_gt hlt) (card_le_card h)
  obtain ⟨X, hX, hgood⟩ := not_subset.mp hn
  let Y (i : Fin q) := e X i
  let B (i : Fin q) : Row a.n := (Y i).val
  have hA' : ∀ i, B i ∈ D := (mem_filter.mp hX).2
  have hnI : X.1 ∉ BadI := fun h => hgood (mem_union_left _
    (mem_product.mpr ⟨h, mem_univ _⟩))
  have hnO : X.2 ∉ BadO := fun h => hgood (mem_union_right _
    (mem_product.mpr ⟨mem_univ _, h⟩))
  have hpI (y : ℕ) (hy : y ≤ b.m) :
      |partnerColumnCount X.1 y - ((q : ℝ) * k / b.m) * y| < A + slope * y := by
    have hnot : ¬ A + slope * min y (b.m - y) ≤
        |partnerColumnCount X.1 y - ((q : ℝ) * k / b.m) * y| :=
      fun h => hnI (mem_filter.mpr ⟨mem_univ _, y, hy, h⟩)
    exact (lt_of_not_ge hnot).trans_le (by gcongr; exact min_le_left _ _)
  have hpO (y : ℕ) (hy : y ≤ b.N) :
      |partnerColumnCount X.2 y - ((q : ℝ) * l / b.N) * y| < A + slope * y := by
    have hnot : ¬ A + slope * min y (b.N - y) ≤
        |partnerColumnCount X.2 y - ((q : ℝ) * l / b.N) * y| :=
      fun h => hnO (mem_filter.mpr ⟨mem_univ _, y, hy, h⟩)
    exact (lt_of_not_ge hnot).trans_le (by gcongr; exact min_le_left _ _)
  refine ⟨B, fun i => ⟨hoff ▸ (Y i).property, hA' i⟩, ?_, ?_⟩
  · intro y hy
    have hrow (i : Fin q) : (prefixCount y (X.1 i).val : ℝ) =
        (prefixCount b.m (B i) : ℝ) - prefixCount (b.m - y) (B i) := by
      have heq := rankProductEquiv_inside_prefix b k l hm hkl (Y i) y hy
      dsimp [Y, e, productPartnerEquiv] at heq
      rw [Equiv.apply_symm_apply] at heq
      have hc : prefixCount (b.m - y) (B i) ≤ prefixCount b.m (B i) :=
        card_le_card fun z hz => mem_inter.mpr
          ⟨(mem_inter.mp hz).1, mem_initialSegment.mpr
            ((mem_initialSegment.mp (mem_inter.mp hz).2).trans_le (Nat.sub_le ..))⟩
      rw [← Nat.cast_sub hc]
      exact_mod_cast heq
    have hsum : partnerColumnCount X.1 y = prefixTotal B b.m - prefixTotal B (b.m - y) := by
      unfold partnerColumnCount partnerHistory prefixTotal
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => hrow i
    have h := le_abs_self (partnerColumnCount X.1 y - ((q : ℝ) * k / b.m) * y)
    have h' := h.trans (hpI y hy).le
    rw [hsum] at h'
    have hk' : ((q : ℝ) * k / b.m) * y ≤ (q : ℝ) * b.a * y := by
      unfold Split.a
      rw [← mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right (by gcongr; exact_mod_cast Nat.sub_le b.K s') (by positivity)
    linarith only [hk', h']
  · intro y hy
    have hrow (i : Fin q) : (prefixCount y (X.2 i).val : ℝ) =
        (prefixCount (b.m + y) (B i) : ℝ) - prefixCount b.m (B i) := by
      have heq := rankProductEquiv_outside_prefix b k l hm hkl (Y i) y
      dsimp [Y, e, productPartnerEquiv] at heq
      rw [Equiv.apply_symm_apply] at heq
      have hc : prefixCount b.m (B i) ≤ prefixCount (b.m + y) (B i) :=
        card_le_card fun z hz => mem_inter.mpr
          ⟨(mem_inter.mp hz).1, mem_initialSegment.mpr
            ((mem_initialSegment.mp (mem_inter.mp hz).2).trans_le (Nat.le_add_right ..))⟩
      rw [← Nat.cast_sub hc]
      exact_mod_cast heq
    have hsum : partnerColumnCount X.2 y = prefixTotal B (b.m + y) - prefixTotal B b.m := by
      unfold partnerColumnCount partnerHistory prefixTotal
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => hrow i
    have h := neg_abs_le (partnerColumnCount X.2 y - ((q : ℝ) * l / b.N) * y)
    have h' := (neg_le_neg (hpO y hy).le).trans h
    rw [hsum] at h'
    have hl' : (q : ℝ) * b.e * y ≤ ((q : ℝ) * l / b.N) * y := by
      unfold Split.e
      rw [← mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right (by gcongr; exact_mod_cast Nat.le_add_right b.g s') (by positivity)
    linarith only [hl', h']

end WindowRanks
