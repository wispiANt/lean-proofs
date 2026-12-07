module

public import YC4.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # 4-cycle classification, packing bound, positive-arc count

Weights L, M, H, Z = 3, 4, 5, 0 (twelfths). Arc-kind counts enter `nu_bound` only as upper bounds. -/

namespace YusterC4

open Finset
open scoped Classical

/-- Weight in twelfths. -/
noncomputable def wt (σ : Setup) (u w : V) : ℕ :=
  if IsLArc u w then 3 else if IsMArc σ u w then 4 else if IsHArc σ u w then 5 else 0

private theorem signed_count_on (σ : Setup) (hI : Indep σ) {ι : Type} (T : Finset ι)
    (par : ι → Par) (sgn : ι → ℤ) (c : ι → F)
    (hsgn : ∀ k ∈ T, sgn k = 1 ∨ sgn k = -1) (hc : ∀ k ∈ T, σ.ell (c k) = 1)
    (hP : (T.image par).card ≤ 12) (hocc : ∀ i, #(T.filter fun k => par k = i) ≤ 4)
    (hsum : ∑ k ∈ T, (sgn k : F) • gen (σ.par (par k)) (c k) = 0) :
    ∀ i, ∑ k ∈ T.filter (fun k => par k = i), sgn k = 0 := by
  classical
  let U (i : Par) := T.filter (fun k => par k = i)
  let coeff (i : Par) : F := ∑ k ∈ U i, (sgn k : F) * c k
  have hg : ∑ i ∈ T.image par, gen (σ.par i) (coeff i) =
      ∑ k ∈ T, (sgn k : F) • gen (σ.par (par k)) (c k) := by
    funext j
    simp only [Finset.sum_apply, gen, coeff, sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← sum_fiberwise_of_maps_to (g := par) (fun k hk => mem_image_of_mem _ hk)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2]
  intro i
  change ∑ k ∈ U i, sgn k = 0
  by_cases hi : i ∈ T.image par
  · have hz := congrArg σ.ell (hI _ coeff hP (hg.trans hsum) i hi)
    have hmod : ((∑ k ∈ U i, sgn k : ℤ) : ZMod 5) = 0 := by
      rw [Int.cast_sum, ← map_zero σ.ell, ← hz]
      simp only [coeff, map_sum]
      apply sum_congr rfl
      intro k hk
      have hm := (mem_filter.mp hk).1
      rcases hsgn k hm with he | he <;> simp [he, hc k hm]
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hmod
    have hlo : -(#(U i) : ℤ) ≤ ∑ k ∈ U i, sgn k := by
      simpa using (sum_le_sum (s := U i) (f := fun _ => (-1 : ℤ)) (g := sgn) fun k hk => by
        rcases hsgn k (mem_filter.mp hk).1 with he | he <;> omega)
    have hhi : ∑ k ∈ U i, sgn k ≤ (#(U i) : ℤ) := by
      simpa using (sum_le_sum (s := U i) (f := sgn) (g := fun _ => (1 : ℤ)) fun k hk => by
        rcases hsgn k (mem_filter.mp hk).1 with he | he <;> omega)
    have hcard : #(U i) ≤ 4 := hocc i
    omega
  · apply sum_eq_zero
    intro k hk
    obtain ⟨hm, he⟩ := mem_filter.mp hk
    exact (hi (mem_image.mpr ⟨k, hm, he⟩)).elim

/-- Signed count: a vanishing sum of generators over at most 12 parameters, each parameter
with at most four occurrences of sign `±1` and scalars in `B`, has every signed count zero. -/
theorem signed_count (σ : Setup) (hI : Indep σ) (ι : Type) [Fintype ι] (par : ι → Par)
    (sgn : ι → ℤ) (c : ι → F) (hsgn : ∀ k, sgn k = 1 ∨ sgn k = -1) (hc : ∀ k, σ.ell (c k) = 1)
    (hP : (univ.image par).card ≤ 12) (hocc : ∀ i, #(univ.filter fun k => par k = i) ≤ 4)
    (hsum : ∑ k, (sgn k : F) • gen (σ.par (par k)) (c k) = 0) :
    ∀ i, ∑ k ∈ univ.filter (fun k => par k = i), sgn k = 0 := by
  exact signed_count_on σ hI univ par sgn c (fun k _ => hsgn k) (fun k _ => hc k) hP hocc hsum

private theorem adm_singleton (σ : Setup) (p : Lab) (hp : σ.ell p.2 = 1) : Adm σ {p} := by
  refine ⟨by simp, ?_, ?_⟩
  · simpa using hp
  · intro x hx y hy _
    have hx' : x = p := mem_singleton.mp hx
    have hy' : y = p := mem_singleton.mp hy
    exact hx'.trans hy'.symm

private theorem adm_empty (σ : Setup) : Adm σ ∅ := by
  refine ⟨by simp, by simp, ?_⟩
  intro x hx
  exact (notMem_empty x hx).elim

private theorem positive_label_unique (σ : Setup) (hLF : LabelFacts σ) {p r : Lab}
    (hp : σ.ell p.2 = 1) (hr : σ.ell r.2 = 1)
    (he : gen (σ.par p.1) p.2 = gen (σ.par r.1) r.2) : p = r := by
  simpa using hLF.1 {p} {r} (adm_singleton σ p hp) (adm_singleton σ r hr) (by simpa [lsum] using he)

private theorem not_M_and_H (σ : Setup) (hLF : LabelFacts σ) {u w : V}
    (hm : IsMArc σ u w) (hh : IsHArc σ u w) : False := by
  obtain ⟨_, i, hi, x, hx, hm⟩ := hm
  obtain ⟨_, j, hj, y, hy, hh⟩ := hh
  have he := positive_label_unique σ hLF (p := (i, x)) (r := (j, y)) hx hy
    (add_left_cancel (hm.symm.trans hh))
  have hij : i.val = j.val := congrArg (fun p : Lab => p.1.val) he
  omega

-- Start each step at weight 3; M adds 1 and H adds 2. Each closure subtracts
-- at least 3, since a two-label closure includes an H label.
private def labelScore (i : Par) : ℤ := if i.val < t then 2 else 1

private theorem one_le_labelScore (i : Par) : 1 ≤ labelScore i := by
  unfold labelScore
  split <;> omega

private theorem score_ge_card (A : Finset Lab) : (#A : ℤ) ≤ ∑ p ∈ A, labelScore p.1 := by
  simpa using (sum_le_sum (s := A) (f := fun _ => (1 : ℤ)) fun p _ => one_le_labelScore p.1)

private structure PackingStep (σ : Setup) (u w : V) where
  labels : Finset Lab
  adm : Adm σ labels
  sign : ℤ
  sign_cases : sign = 1 ∨ sign = -1
  displacement : w.1 - u.1 = ∑ p ∈ labels, (sign : F) • gen (σ.par p.1) p.2
  weight : 3 + (∑ p ∈ labels, sign * labelScore p.1) ≤ (wt σ u w : ℤ)

private theorem packingStep_nonempty (σ : Setup) (hLF : LabelFacts σ) {u w : V}
    (h : (G σ).Adj u w) : Nonempty (PackingStep σ u w) := by
  rcases h.2 with hl | hm | hh | hz | hz
  · refine ⟨⟨∅, adm_empty σ, 1, Or.inl rfl, ?_, ?_⟩⟩
    · simp [hl.1]
    · simp [wt, hl]
  · have hn : ¬ IsLArc u w := fun hl => hl.2 hm.1
    have hm' := hm
    obtain ⟨_, i, hi, x, hx, he⟩ := hm'
    refine ⟨⟨{(i, x)}, adm_singleton σ (i, x) hx, 1, Or.inl rfl, ?_, ?_⟩⟩
    · simp only [he, Int.cast_one, one_smul, sum_singleton]
      abel
    · simp [wt, hn, hm, labelScore, Nat.not_lt_of_ge hi]
  · have hn : ¬ IsLArc u w := fun hl => hl.2 hh.1
    have hnm : ¬ IsMArc σ u w := fun hm => not_M_and_H σ hLF hm hh
    have hh' := hh
    obtain ⟨_, i, hi, x, hx, he⟩ := hh'
    refine ⟨⟨{(i, x)}, adm_singleton σ (i, x) hx, 1, Or.inl rfl, ?_, ?_⟩⟩
    · simp only [he, Int.cast_one, one_smul, sum_singleton]
      abel
    · simp [wt, hn, hnm, hh, labelScore, hi]
  · obtain ⟨_, A, hcard, hadm, ⟨p, hp, hH⟩, he⟩ := hz
    refine ⟨⟨A, hadm, -1, Or.inr rfl, ?_, ?_⟩⟩
    · rw [he]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, sum_neg_distrib, lsum]
      abel
    · have hs := score_ge_card (A.erase p)
      have hsize := card_erase_add_one hp
      have eq := sum_erase_add _ (fun p : Lab => labelScore p.1) hp
      have hscore : labelScore p.1 = 2 := by simp [labelScore, hH]
      simp only [neg_mul, one_mul, sum_neg_distrib]
      omega
  · obtain ⟨_, A, hcard, hadm, he⟩ := hz
    refine ⟨⟨A, hadm, -1, Or.inr rfl, ?_, ?_⟩⟩
    · rw [he]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, sum_neg_distrib, lsum]
      abel
    · have hs := score_ge_card A
      simp only [neg_mul, one_mul, sum_neg_distrib]
      omega

/-- Every directed 4-cycle has weight at least 12. -/
theorem c4_weight (σ : Setup) (hI : Indep σ) (hLF : LabelFacts σ) (a b c d : V)
    (h : IsC4 (G σ) a b c d) : 12 ≤ wt σ a b + wt σ b c + wt σ c d + wt σ d a := by
  classical
  obtain ⟨_, _, _, _, _, _, hab, hbc, hcd, hda⟩ := h
  let edges : Fin 4 → V × V := ![(a, b), (b, c), (c, d), (d, a)]
  have adj (j : Fin 4) : (G σ).Adj (edges j).1 (edges j).2 := by
    fin_cases j
    · exact hab
    · exact hbc
    · exact hcd
    · exact hda
  let E (j : Fin 4) := Classical.choice (packingStep_nonempty σ hLF (adj j))
  let A (j : Fin 4) := (E j).labels
  let T : Finset (Σ _ : Fin 4, Lab) := univ.sigma A
  let par (p : Σ _ : Fin 4, Lab) := p.2.1
  let sgn (p : Σ _ : Fin 4, Lab) := (E p.1).sign
  have hP : #(T.image par) ≤ 12 := by
    refine card_image_le.trans ?_
    rw [show #T = ∑ j : Fin 4, #(A j) from card_sigma _ _, Fin.sum_univ_four]
    have hsize (j : Fin 4) : #(A j) ≤ 3 := (E j).adm.1
    have := hsize 0
    have := hsize 1
    have := hsize 2
    have := hsize 3
    omega
  have hocc (i : Par) : #(T.filter fun k => par k = i) ≤ 4 := by
    calc
      _ ≤ #(univ : Finset (Fin 4)) := by
        apply card_le_card_of_injOn Sigma.fst (fun _ _ => mem_univ _)
        intro x hx y hy he
        rcases x with ⟨j, p⟩
        rcases y with ⟨k, r⟩
        change j = k at he
        subst k
        obtain ⟨hp, hip⟩ := mem_filter.mp hx
        obtain ⟨hr, hir⟩ := mem_filter.mp hy
        have eq : p = r := (E j).adm.2.2 (mem_sigma.mp hp).2 (mem_sigma.mp hr).2 (hip.trans hir.symm)
        rw [eq]
      _ = 4 := by simp
  have hsum : ∑ p ∈ T, (sgn p : F) • gen (σ.par (par p)) p.2.2 = 0 := by
    simp only [T, sum_sigma, sgn, par, A, ← (E _).displacement, Fin.sum_univ_four]
    change b.1 - a.1 + (c.1 - b.1) + (d.1 - c.1) + (a.1 - d.1) = 0
    abel
  have bal := signed_count_on σ hI T par sgn (fun p => p.2.2)
    (fun p _ => (E p.1).sign_cases) (fun p hp => (E p.1).adm.2.1 p.2 (mem_sigma.mp hp).2) hP hocc hsum
  -- Each label contributes its parameter's score, so each fiber contributes zero.
  have hz : ∑ p ∈ T, sgn p * labelScore (par p) = 0 := by
    rw [← sum_fiberwise_of_maps_to (g := par) (fun p hp => mem_image_of_mem _ hp)]
    apply sum_eq_zero
    intro i _
    calc
      _ = ∑ p ∈ T.filter (fun p => par p = i), sgn p * labelScore i :=
        sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
      _ = 0 := by rw [← sum_mul, bal i, zero_mul]
  have hw := sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ => (E j).weight)
  simp only [T, sum_sigma, sgn, par, A] at hz
  rw [sum_add_distrib] at hw
  have hw' : 12 ≤ ∑ j : Fin 4, (wt σ (edges j).1 (edges j).2 : ℤ) := by
    simpa [hz] using hw
  rw [Fin.sum_univ_four] at hw'
  change (12 : ℤ) ≤ (wt σ a b : ℤ) + wt σ b c + wt σ c d + wt σ d a at hw'
  exact_mod_cast hw'

private theorem packing_vertex_card (hF : FieldCard) : Fintype.card V = N := by
  unfold FieldCard at hF
  simp [V, X, N, nV, hF, Fintype.card_pi]

private theorem layer_arcs_card (hF : FieldCard) :
    #(univ.filter fun e : V × V => IsLArc e.1 e.2) = N * a0 := by
  let L := univ.filter fun e : V × V => IsLArc e.1 e.2
  change #L = _
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset V)) (fun _ _ => mem_univ _)]
  have hf (u : V) : #(L.filter fun e => e.1 = u) = a0 := by
    let emb : Fin s ↪ V × V := ⟨fun j => (u, (u.1, j)), fun _ _ he => congrArg (fun e : V × V => e.2.2) he⟩
    have he : L.filter (fun e => e.1 = u) = (univ.erase u.2).map emb := by
      ext ⟨x, y⟩
      simp only [L, mem_filter, mem_univ, true_and, mem_map, mem_erase, and_true]
      constructor
      · rintro ⟨⟨hb, hj⟩, rfl⟩
        exact ⟨y.2, Ne.symm hj, Prod.ext rfl (Prod.ext hb rfl)⟩
      · rintro ⟨j, hj, he⟩
        change (u, (u.1, j)) = (x, y) at he
        cases he
        exact ⟨⟨rfl, Ne.symm hj⟩, rfl⟩
    rw [he, card_map, card_erase_of_mem (mem_univ _)]
    simp [a0]
  simp [hf, packing_vertex_card hF]

private theorem forward_arcs_card (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hLF : LabelFacts σ)
    (J : Finset Par) :
    #(univ.filter fun e : V × V => e.1.2 = e.2.2 ∧ ∃ i ∈ J,
        ∃ x, σ.ell x = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) x) = N * (#J * b) := by
  let D := (univ : Finset V) ×ˢ (J ×ˢ Bset σ.ell)
  let f : V × Lab → V × V := fun z => (z.1, (z.1.1 + gen (σ.par z.2.1) z.2.2, z.1.2))
  have he : (univ.filter fun e : V × V => e.1.2 = e.2.2 ∧ ∃ i ∈ J,
      ∃ x, σ.ell x = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) x) = D.image f := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_image, D, mem_product, Bset]
    constructor
    · rintro ⟨hl, i, hi, x, hx, he⟩
      exact ⟨(e.1, i, x), ⟨hi, hx⟩, Prod.ext rfl (Prod.ext he.symm hl)⟩
    · rintro ⟨⟨u, i, x⟩, ⟨hi, hx⟩, he⟩
      rw [← he]
      exact ⟨rfl, i, hi, x, hx, rfl⟩
  have hinj : Set.InjOn f D := by
    rintro ⟨u, p⟩ hp ⟨w, r⟩ hr heq
    have huw : u = w := congrArg Prod.fst heq
    subst w
    have hgen := add_left_cancel (congrArg (fun e : V × V => e.2.1) heq)
    have hBmem (z : V × Lab) (hz : z ∈ D) : σ.ell z.2.2 = 1 :=
      (mem_filter.mp (mem_product.mp (mem_product.mp hz).2).2).2
    exact Prod.ext rfl (positive_label_unique σ hLF (hBmem _ hp) (hBmem _ hr) hgen)
  rw [he, card_image_of_injOn hinj]
  simp only [D, card_product, card_univ, packing_vertex_card hF, show #(Bset σ.ell) = b from hB]

private def packing_firstM : Par := ⟨t, by norm_num [t]⟩

private theorem m_arcs_card (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hLF : LabelFacts σ) :
    #(univ.filter fun e : V × V => IsMArc σ e.1 e.2) = N * degM := by
  have hj : #(Ici packing_firstM) = 2 * t := by rw [Fin.card_Ici]; rfl
  have he : (univ.filter fun e : V × V => IsMArc σ e.1 e.2) =
      (univ.filter fun e : V × V => e.1.2 = e.2.2 ∧ ∃ i ∈ Ici packing_firstM,
        ∃ x, σ.ell x = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) x) := by
    ext e
    simp only [mem_filter]
    simp only [IsMArc, mem_Ici]
    rfl
  rw [he, forward_arcs_card σ hF hB hLF, hj]
  rfl

private theorem h_arcs_card (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hLF : LabelFacts σ) :
    #(univ.filter fun e : V × V => IsHArc σ e.1 e.2) = N * degH := by
  have hj : #(Iio packing_firstM) = t := by rw [Fin.card_Iio]; rfl
  have he : (univ.filter fun e : V × V => IsHArc σ e.1 e.2) =
      (univ.filter fun e : V × V => e.1.2 = e.2.2 ∧ ∃ i ∈ Iio packing_firstM,
        ∃ x, σ.ell x = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) x) := by
    ext e
    simp only [mem_filter]
    simp only [IsHArc, mem_Iio]
    rfl
  rw [he, forward_arcs_card σ hF hB hLF, hj]
  rfl

private theorem cycle_arcs_weight (σ : Setup) (hI : Indep σ) (hLF : LabelFacts σ)
    (a b c d : V) (h : IsC4 (G σ) a b c d) :
    12 ≤ ∑ e ∈ c4Arcs a b c d, wt σ e.1 e.2 := by
  classical
  have hw := c4_weight σ hI hLF a b c d h
  obtain ⟨hab, hac, had, hbc, hbd, hcd, _⟩ := h
  simpa [c4Arcs, sum_insert, Prod.mk.injEq, hab, hac, had, hbc, hbd, hcd, add_assoc] using hw

/-- `ν₄ ≤ U = N(3a₀ + 4m + 5h)/12`. -/
theorem nu_bound (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hI : Indep σ) (hLF : LabelFacts σ) :
    12 * nu4 (G σ) ≤ N * (3 * a0 + 4 * degM + 5 * degH) := by
  classical
  let weight (e : V × V) := wt σ e.1 e.2
  let W := ∑ e : V × V, weight e
  have htotal : W = N * (3 * a0 + 4 * degM + 5 * degH) := by
    have hw (e : V × V) : weight e = (if IsLArc e.1 e.2 then 3 else 0) +
        (if IsMArc σ e.1 e.2 then 4 else 0) + (if IsHArc σ e.1 e.2 then 5 else 0) := by
      by_cases hl : IsLArc e.1 e.2
      · have hm : ¬ IsMArc σ e.1 e.2 := fun hm => hl.2 hm.1
        have hh : ¬ IsHArc σ e.1 e.2 := fun hh => hl.2 hh.1
        simp [weight, wt, hl, hm, hh]
      · by_cases hm : IsMArc σ e.1 e.2
        · have hh : ¬ IsHArc σ e.1 e.2 := fun hh => not_M_and_H σ hLF hm hh
          simp [weight, wt, hl, hm, hh]
        · simp [weight, wt, hl, hm]
    simp only [W, hw, sum_add_distrib]
    rw [← sum_filter, ← sum_filter, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, layer_arcs_card hF, m_arcs_card σ hF hB hLF,
      h_arcs_card σ hF hB hLF]
    ring
  rw [← htotal, Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp
  unfold nu4
  apply Finset.sup_le_iff.mpr
  intro P hP
  have hp := (mem_filter.mp hP).2
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
  calc
    #P * 12 = ∑ C ∈ P, (12 : ℕ) := by simp
    _ ≤ ∑ C ∈ P, ∑ e ∈ C, weight e := by
      apply sum_le_sum
      intro C hC
      obtain ⟨a, b, c, d, h, rfl⟩ := hp.1 C hC
      exact cycle_arcs_weight σ hI hLF a b c d h
    _ = ∑ e ∈ P.biUnion id, weight e := (sum_biUnion hp.2).symm
    _ ≤ W := sum_le_sum_of_subset (subset_univ _)

/-- Exactly `N(a₀ + m + h)` positive arcs. -/
theorem pos_count (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hLF : LabelFacts σ) :
    #(univ.filter fun e : V × V => IsLArc e.1 e.2 ∨ IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) =
      N * (a0 + degM + degH) := by
  classical
  let L := univ.filter fun e : V × V => IsLArc e.1 e.2
  let M := univ.filter fun e : V × V => IsMArc σ e.1 e.2
  let H := univ.filter fun e : V × V => IsHArc σ e.1 e.2
  have he : (univ.filter fun e : V × V => IsLArc e.1 e.2 ∨ IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) = L ∪ (M ∪ H) := by
    ext e
    simp [L, M, H]
  have hl : Disjoint L (M ∪ H) := disjoint_left.mpr fun e he he' => by
    have hl : IsLArc e.1 e.2 := (mem_filter.mp he).2
    rcases mem_union.mp he' with hm | hh
    · exact hl.2 (show IsMArc σ e.1 e.2 from (mem_filter.mp hm).2).1
    · exact hl.2 (show IsHArc σ e.1 e.2 from (mem_filter.mp hh).2).1
  have hmh : Disjoint M H := disjoint_left.mpr fun _ hm hh =>
    not_M_and_H σ hLF (mem_filter.mp hm).2 (mem_filter.mp hh).2
  rw [he, card_union_of_disjoint hl, card_union_of_disjoint hmh]
  simp only [L, M, H, layer_arcs_card hF, m_arcs_card σ hF hB hLF, h_arcs_card σ hF hB hLF, Nat.mul_add]
  ac_rfl

private theorem no_positive_closure (σ : Setup) (hLF : LabelFacts σ) {u w : V}
    (hp : IsLArc u w ∨ IsMArc σ u w ∨ IsHArc σ u w)
    (hz : IsZ2Arc σ u w ∨ IsZ3Arc σ u w) : False := by
  have hp' : ∃ A : Finset Lab, Adm σ A ∧ w.1 = u.1 + lsum σ A := by
    rcases hp with hl | hm | hh
    · exact ⟨∅, adm_empty σ, by simp [lsum, hl.1]⟩
    · obtain ⟨_, i, _, x, hx, he⟩ := hm
      exact ⟨{(i, x)}, adm_singleton σ (i, x) hx, by simpa [lsum] using he⟩
    · obtain ⟨_, i, _, x, hx, he⟩ := hh
      exact ⟨{(i, x)}, adm_singleton σ (i, x) hx, by simpa [lsum] using he⟩
  have hz' : ∃ A : Finset Lab, Adm σ A ∧ A.Nonempty ∧ w.1 = u.1 - lsum σ A := by
    rcases hz with hz | hz
    · obtain ⟨_, A, _, ha, ⟨p, hp, _⟩, he⟩ := hz
      exact ⟨A, ha, ⟨p, hp⟩, he⟩
    · obtain ⟨_, A, hc, ha, he⟩ := hz
      exact ⟨A, ha, card_pos.mp (by omega), he⟩
  obtain ⟨P, hP, heP⟩ := hp'
  obtain ⟨Z, hZ, hn, heZ⟩ := hz'
  have hzero : lsum σ P + lsum σ Z = 0 := by
    have h1 : w.1 - u.1 = lsum σ P := by rw [heP, add_comm u.1, add_sub_cancel_right]
    have h2 : w.1 - u.1 = -lsum σ Z := by rw [heZ]; abel
    rw [← h1, h2, neg_add_cancel]
  exact hn.ne_empty (hLF.2 P Z hP hZ hzero).2

/-- Lemma 4.14, first line: `|S| ≥ N(a₀+m+h) - R_L - R_MH + D_Z` (positive and Z kinds are
disjoint). -/
theorem cover_count (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hLF : LabelFacts σ)
    (S : Finset (V × V)) : N * (a0 + degM + degH) + DZ σ S ≤ S.card + RL S + RMH σ S := by
  classical
  let P := univ.filter fun e : V × V => IsLArc e.1 e.2 ∨ IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2
  let D := P.filter fun e => e ∈ S
  let R := P.filter fun e => e ∉ S
  let Z := univ.filter fun e : V × V => (IsZ2Arc σ e.1 e.2 ∨ IsZ3Arc σ e.1 e.2) ∧ e ∈ S
  have hsplit : #D + #R = #P := card_filter_add_card_filter_not _
  have hdisj : Disjoint D Z := disjoint_left.mpr fun e hd hz =>
    no_positive_closure σ hLF (mem_filter.mp (mem_filter.mp hd).1).2 (mem_filter.mp hz).2.1
  have hdel : #D + #Z ≤ #S := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (fun e he => (mem_union.mp he).elim
      (fun hd => (mem_filter.mp hd).2) (fun hz => (mem_filter.mp hz).2.2))
  let L := univ.filter fun e : V × V => IsLArc e.1 e.2 ∧ e ∉ S
  let MH := univ.filter fun e : V × V => (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧ e ∉ S
  have hret : R = L ∪ MH := by
    ext e
    simp [R, P, L, MH]
    tauto
  have hret' : #R ≤ RL S + RMH σ S := by
    rw [hret]
    exact card_union_le L MH
  have hpos : #P = N * (a0 + degM + degH) := pos_count σ hF hB hLF
  change N * (a0 + degM + degH) + #Z ≤ S.card + RL S + RMH σ S
  omega

#print axioms signed_count
#print axioms c4_weight
#print axioms nu_bound
#print axioms pos_count
#print axioms cover_count

end YusterC4
