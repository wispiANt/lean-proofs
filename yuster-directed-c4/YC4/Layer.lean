module

public import YC4.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # forward bucket, dead incidence, sum over layers

Consumes `MixingBound` (Mixing) and `ChargingBound` (Charging) as hypotheses. Original cut counts
bound retained ones; no label facts are needed (an arc has at least one label, so arcs ≤ labels). -/

namespace YusterC4

open Finset
open scoped Classical

/-- Live vertices of layer `j` (base points). -/
noncomputable def liveCount (S : Finset (V × V)) (j : Fin s) : ℕ :=
  #(univ.filter fun x : X => Live S (x, j))

private def firstM : Par := ⟨t, by norm_num [t]⟩

private noncomputable def mParams (σ : Setup) : Finset F := (Ici firstM).image σ.par
private noncomputable def hParams (σ : Setup) : Finset F := (Iio firstM).image σ.par

private lemma mParams_card (σ : Setup) : #(mParams σ) = 2 * t := by
  rw [mParams, card_image_of_injective _ σ.par_inj, Fin.card_Ici]
  rfl

private lemma hParams_card (σ : Setup) : #(hParams σ) = t := by
  rw [hParams, card_image_of_injective _ σ.par_inj, Fin.card_Iio]
  rfl

private lemma base_card (hF : FieldCard) : Fintype.card X = nV := by
  unfold FieldCard at hF
  simp [X, nV, hF, Fintype.card_pi]

/-- Lift a cut counted by labels to arcs in layer `j`; images need not be injective. -/
private noncomputable def cutArcs (σ : Setup) (A : Finset F) (P Q : Finset X) (j : Fin s) :
    Finset (V × V) :=
  ((P ×ˢ (A ×ˢ Bset σ.ell)).filter fun z => z.1 + gen z.2.1 z.2.2 ∈ Q).image
    (fun z => ((z.1, j), (z.1 + gen z.2.1 z.2.2, j)))

private lemma mem_cutArcs (σ : Setup) (A : Finset F) (P Q : Finset X) (j : Fin s)
    (e : V × V) (hj : e.1.2 = j) (hj' : e.2.2 = j) (hp : e.1.1 ∈ P) (hq : e.2.1 ∈ Q)
    (i : Par) (hi : σ.par i ∈ A) (c : F) (hc : σ.ell c = 1)
    (he : e.2.1 = e.1.1 + gen (σ.par i) c) : e ∈ cutArcs σ A P Q j := by
  unfold cutArcs
  refine mem_image.mpr ⟨(e.1.1, σ.par i, c), ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, mem_product.mpr ⟨hi,
      mem_filter.mpr ⟨mem_univ _, hc⟩⟩⟩, he ▸ hq⟩
  · exact Prod.ext (Prod.ext rfl hj.symm) (Prod.ext he.symm hj'.symm)

private lemma fwd_cuts (σ : Setup) (S : Finset (V × V)) (j : Fin s) :
    #(Fwd σ S j) ≤
    cut σ.ell (mParams σ) (U0 σ S j) (U1 σ S j) +
    cut σ.ell (mParams σ) (U1 σ S j) (U2 σ S j) +
    cut σ.ell (mParams σ) (U0 σ S j) (U2 σ S j) +
    cut σ.ell (hParams σ) (U0 σ S j) (U2 σ S j) := by
  let A := cutArcs σ (mParams σ) (U0 σ S j) (U1 σ S j) j
  let B := cutArcs σ (mParams σ) (U1 σ S j) (U2 σ S j) j
  let C := cutArcs σ (mParams σ) (U0 σ S j) (U2 σ S j) j
  let D := cutArcs σ (hParams σ) (U0 σ S j) (U2 σ S j) j
  have hsub : Fwd σ S j ⊆ A ∪ B ∪ C ∪ D := by
    intro e he
    rcases mem_filter.mp he with ⟨hLive, hkind⟩
    have hj := (mem_filter.mp hLive).2.1
    rcases hkind with ⟨⟨hl, i, hi, c, hc, hd⟩, hcuts⟩ | ⟨⟨hl, i, hi, c, hc, hd⟩, hp, hq⟩
    · have hi' : σ.par i ∈ mParams σ := mem_image.mpr ⟨i, mem_Ici.mpr hi, rfl⟩
      rcases hcuts with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_cutArcs σ _ _ _ j e hj (hl.symm.trans hj) hp hq i hi' c hc hd)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_cutArcs σ _ _ _ j e hj (hl.symm.trans hj) hp hq i hi' c hc hd)))
      · exact mem_union_left _ (mem_union_right _
          (mem_cutArcs σ _ _ _ j e hj (hl.symm.trans hj) hp hq i hi' c hc hd))
    · have hi' : σ.par i ∈ hParams σ := mem_image.mpr ⟨i, mem_Iio.mpr hi, rfl⟩
      exact mem_union_right _ (mem_cutArcs σ _ _ _ j e hj (hl.symm.trans hj) hp hq i hi' c hc hd)
  calc
    _ ≤ #(A ∪ B ∪ C ∪ D) := card_le_card hsub
    _ ≤ #A + #B + #C + #D :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A B) _)) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le)
      card_image_le) card_image_le

private lemma live_classes (σ : Setup) (S : Finset (V × V)) (j : Fin s) :
    #(U0 σ S j) + #(U1 σ S j) + #(U2 σ S j) = liveCount S j := by
  have hm (x : X) : x ∈ U0 σ S j ↔ Live S (x, j) ∧ inD σ S j (x, j) < K := by simp [U0]
  have hn (x : X) : x ∈ U1 σ S j ↔ Live S (x, j) ∧ K ≤ inD σ S j (x, j) ∧ K ≤ outD σ S j (x, j) := by
    simp [U1]
  have ho (x : X) : x ∈ U2 σ S j ↔ Live S (x, j) ∧ K ≤ inD σ S j (x, j) ∧ outD σ S j (x, j) < K := by
    simp [U2]
  have h01 : Disjoint (U0 σ S j) (U1 σ S j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (Nat.not_lt_of_ge ((hn x).mp hy).2.1) ((hm x).mp hx).2
  have h012 : Disjoint (U0 σ S j ∪ U1 σ S j) (U2 σ S j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hx with hx | hx
    · exact (Nat.not_lt_of_ge ((ho x).mp hy).2.1) ((hm x).mp hx).2
    · exact (Nat.not_lt_of_ge ((hn x).mp hx).2.2) ((ho x).mp hy).2.2
  have hun : U0 σ S j ∪ U1 σ S j ∪ U2 σ S j = univ.filter (fun x : X => Live S (x, j)) := by
    ext x
    simp only [mem_union, hm, hn, ho, mem_filter, mem_univ, true_and]
    by_cases hi : inD σ S j (x, j) < K
    · simp [hi, Nat.not_le_of_lt hi]
    · by_cases hj : outD σ S j (x, j) < K
      · simp [hi, Nat.le_of_not_gt hi, hj, Nat.not_le_of_lt hj]
      · simp [hi, Nat.le_of_not_gt hi, hj, Nat.le_of_not_gt hj]
  rw [← card_union_of_disjoint h01, ← card_union_of_disjoint h012, hun, liveCount]

private lemma quad_cut (x y z n : ℝ) (hw : 0 ≤ x + y + z) (h : x + y + z ≤ n) :
    5 * (x*y + y*z) + (15/2) * x*z ≤ 2 * n * (x + y + z) := by
  nlinarith only [sq_nonneg (x-z), sq_nonneg (5*(x+z)-4*(x+y+z)),
    mul_nonneg hw (sub_nonneg.mpr h)]

/-- Lemma 4.11: `|F_j| ≤ n[(2m/5)(1-η) + λ]`, where `n(1-η)` is the live count of the layer
(four cuts, then `xy + yz + 3xz/2 ≤ 2w/5`). -/
theorem fwd_bound (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hMix : MixingBound σ.ell)
    (S : Finset (V × V)) (j : Fin s) :
    5 * #(Fwd σ S j) ≤ 2 * degM * liveCount S j + 5 * nV * lam := by
  have hn : 0 < (nV : ℝ) := by
    exact_mod_cast (show 0 < nV from Nat.pow_pos (by norm_num [q]))
  have hmix (A : Finset F) (P Q : Finset X) :
      4 * (nV : ℝ) * cut σ.ell A P Q ≤
        4 * (A.card * b : ℝ) * P.card * Q.card + (nV : ℝ)^2 * lam := by
    have h := hMix A P Q
    rw [base_card hF, show (Bset σ.ell).card = b from hB, ← show (lam : ℝ) = 60 * (b : ℝ) by norm_num [lam, b]] at h
    have h' := (le_div_iff₀ hn).mp (show (cut σ.ell A P Q : ℝ) - nV * lam / 4 ≤
      (A.card * b : ℝ) * P.card * Q.card / nV from sub_le_iff_le_add.mpr h)
    nlinarith only [h']
  let P := U0 σ S j
  let Q := U1 σ S j
  let R := U2 σ S j
  have hm : ((mParams σ).card * b : ℝ) = degM := by
    rw [mParams_card]
    norm_num [degM, t, b]
  have hh : ((hParams σ).card * b : ℝ) = (degM : ℝ) / 2 := by
    rw [hParams_card]
    norm_num [degM, t, b]
  have h01 := hmix (mParams σ) P Q
  have h12 := hmix (mParams σ) Q R
  have h02 := hmix (mParams σ) P R
  have hH := hmix (hParams σ) P R
  rw [hm] at h01 h12 h02
  rw [hh] at hH
  have hf : (#(Fwd σ S j) : ℝ) ≤
      (cut σ.ell (mParams σ) P Q : ℝ) + cut σ.ell (mParams σ) Q R +
      cut σ.ell (mParams σ) P R + cut σ.ell (hParams σ) P R := by
    exact_mod_cast fwd_cuts σ S j
  have hclasses : (P.card : ℝ) + Q.card + R.card = liveCount S j := by
    exact_mod_cast live_classes σ S j
  have hlive : liveCount S j ≤ nV := by
    rw [← base_card hF]
    exact card_le_univ _
  have hw : (P.card : ℝ) + Q.card + R.card ≤ nV := by
    rw [hclasses]
    exact_mod_cast hlive
  have hq := mul_le_mul_of_nonneg_left (quad_cut P.card Q.card R.card nV (by positivity) hw)
    (show (0 : ℝ) ≤ degM by positivity)
  rw [hclasses] at hq
  have hscaled : (nV : ℝ) * (5 * #(Fwd σ S j)) ≤
      (nV : ℝ) * (2 * degM * liveCount S j + 5 * nV * lam) := by
    nlinarith only [h01, h12, h02, hH, hq, mul_le_mul_of_nonneg_left hf hn.le]
  exact_mod_cast (le_of_mul_le_mul_left hscaled hn)

set_option maxHeartbeats 40000 in
/-- Lemma 4.12: retained M/H arcs of layer `j` with a dead endpoint number at most `3m` per dead
vertex of the layer (`2(m + h) = 3m`). -/
theorem dead_incidence (σ : Setup) (hB : BCard σ) (S : Finset (V × V)) (j : Fin s) :
    #(univ.filter fun e : V × V => e.1.2 = j ∧ (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧ e ∉ S ∧
        (¬ Live S e.1 ∨ ¬ Live S e.2)) ≤
      3 * degM * #(univ.filter fun x : X => ¬ Live S (x, j)) := by
  generalize hAdef : mParams σ ∪ hParams σ = A
  let W := univ.filter fun x : X => ¬ Live S (x, j)
  let T := W ×ˢ (A ×ˢ Bset σ.ell)
  let out : X × (F × F) → V × V := fun z =>
    ((z.1, j), (z.1 + gen z.2.1 z.2.2, j))
  let inc : X × (F × F) → V × V := fun z =>
    ((z.1 - gen z.2.1 z.2.2, j), (z.1, j))
  have hsub : (univ.filter fun e : V × V => e.1.2 = j ∧ (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧
      e ∉ S ∧ (¬ Live S e.1 ∨ ¬ Live S e.2)) ⊆ T.image out ∪ T.image inc := by
    intro e he
    rcases mem_filter.mp he with ⟨_, hj, hArc, _, hdead⟩
    have hp : ∃ a c, a ∈ A ∧ σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen a c ∧ e.2.2 = j := by
      rcases hArc with ⟨hl, i, hi, c, hc, hd⟩ | ⟨hl, i, hi, c, hc, hd⟩
      · refine ⟨σ.par i, c, ?_, hc, hd, hl.symm.trans hj⟩
        rw [← hAdef]
        exact mem_union_left _ (mem_image.mpr ⟨i, mem_Ici.mpr hi, rfl⟩)
      · refine ⟨σ.par i, c, ?_, hc, hd, hl.symm.trans hj⟩
        rw [← hAdef]
        exact mem_union_right _ (mem_image.mpr ⟨i, mem_Iio.mpr hi, rfl⟩)
    rcases hp with ⟨a, c, ha, hc, hd, hj'⟩
    have hc' : c ∈ Bset σ.ell := by simp [Bset, hc]
    have hl : (a, c) ∈ A ×ˢ Bset σ.ell := by
      rw [mem_product]
      constructor
      · exact ha
      · exact hc'
    rcases hdead with hd₁ | hd₂
    · have hw : e.1.1 ∈ W := by
        apply mem_filter.mpr
        exact ⟨mem_univ _, (show e.1 = (e.1.1, j) from Prod.ext rfl hj) ▸ hd₁⟩
      exact mem_union_left _ (mem_image.mpr ⟨(e.1.1, a, c), mk_mem_product hw hl,
        Prod.ext (Prod.ext rfl hj.symm) (Prod.ext hd.symm hj'.symm)⟩)
    · have hw : e.2.1 ∈ W := by
        apply mem_filter.mpr
        exact ⟨mem_univ _, (show e.2 = (e.2.1, j) from Prod.ext rfl hj') ▸ hd₂⟩
      exact mem_union_right _ (mem_image.mpr ⟨(e.2.1, a, c), mk_mem_product hw hl,
        Prod.ext (Prod.ext (sub_eq_iff_eq_add.mpr hd) hj.symm) (Prod.ext rfl hj'.symm)⟩)
  have hA : #A ≤ 2 * t + t := by
    rw [← hAdef]
    simpa only [mParams_card, hParams_card] using card_union_le (mParams σ) (hParams σ)
  have hc : (Bset σ.ell).card = b := hB
  calc
    _ ≤ #(T.image out ∪ T.image inc) := card_le_card hsub
    _ ≤ #T + #T := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    _ = 2 * (#W * (#A * b)) := by simp only [T, card_product, hc]; ring
    _ ≤ 2 * (#W * ((2 * t + t) * b)) := by gcongr
    _ = _ := by unfold degM; ring

private noncomputable def retainedLayer (σ : Setup) (S : Finset (V × V)) (j : Fin s) :=
  (univ.filter fun e : V × V => (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧ e ∉ S).filter
    fun e => e.1.2 = j

private noncomputable def deadLayer (S : Finset (V × V)) (j : Fin s) :=
  univ.filter fun x : X => ¬ Live S (x, j)

private lemma rmh_sum (σ : Setup) (S : Finset (V × V)) :
    RMH σ S = ∑ j : Fin s, #(retainedLayer σ S j) :=
  card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)

private lemma dead_sum (S : Finset (V × V)) : dead S = ∑ j : Fin s, #(deadLayer S j) := by
  unfold dead
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := (univ : Finset (Fin s)))
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  let emb : X ↪ V := ⟨fun x => (x, j), fun _ _ h => congrArg Prod.fst h⟩
  have he : (univ.filter (fun u : V => ¬ Live S u)).filter (fun u => u.2 = j) = (deadLayer S j).map emb := by
    ext ⟨x, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, deadLayer]
    change (¬ Live S (x, k) ∧ k = j) ↔ ∃ y : X, ¬ Live S (y, j) ∧ (y, j) = (x, k)
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨hy, rfl⟩
  rw [he, card_map]

private lemma dz_sum (σ : Setup) (S : Finset (V × V)) :
    DZ σ S = (∑ j : Fin s, #(D3 σ S j)) + ∑ j : Fin s, #(D2 σ S j) := by
  let Z3 := S.filter fun e => IsZ3Arc σ e.1 e.2
  let Z2 := S.filter fun e => IsZ2Arc σ e.1 e.2
  have hd : Disjoint Z3 Z2 := by
    refine disjoint_left.mpr fun e h3 h2 => ?_
    exact (mem_filter.mp h2).2.1 (mem_filter.mp h3).2.1
  have hu : (univ.filter fun e : V × V => (IsZ2Arc σ e.1 e.2 ∨ IsZ3Arc σ e.1 e.2) ∧ e ∈ S) = Z3 ∪ Z2 := by
    ext e
    simp [Z3, Z2]
    tauto
  have h3 : #Z3 = ∑ j : Fin s, #(D3 σ S j) := by
    simpa only [D3, Z3, filter_filter] using
      (card_eq_sum_card_fiberwise (f := fun e : V × V => e.1.2) (s := Z3)
        (t := univ) (fun _ _ => mem_univ _))
  have h2 : #Z2 = ∑ j : Fin s, #(D2 σ S j) := by
    simpa only [D2, Z2, filter_filter] using
      (card_eq_sum_card_fiberwise (f := fun e : V × V => e.2.2) (s := Z2)
        (t := univ) (fun _ _ => mem_univ _))
  rw [DZ, hu, card_union_of_disjoint hd, h3, h2]

private lemma rmh_layer (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hMix : MixingBound σ.ell)
    (hCh : ChargingBound σ) (S : Finset (V × V)) (hS : IsCover (G σ) S) (j : Fin s) :
    5 * #(retainedLayer σ S j) ≤ 5 * #(D3 σ S j) + 5 * #(D2 σ S j) +
      nV * (5 * (K - 1) + 5 * lam + 2 * degM) + 13 * degM * #(deadLayer S j) := by
  have hp := card_filter_add_card_filter_not (s := retainedLayer σ S j)
    (p := fun e => Live S e.1 ∧ Live S e.2)
  rw [show (retainedLayer σ S j).filter (fun e => Live S e.1 ∧ Live S e.2) = LiveMH σ S j by
    ext e; simp only [retainedLayer, LiveMH, mem_filter, mem_univ, true_and]; tauto] at hp
  rw [show (retainedLayer σ S j).filter (fun e => ¬ (Live S e.1 ∧ Live S e.2)) =
      univ.filter (fun e : V × V => e.1.2 = j ∧ (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧ e ∉ S ∧
        (¬ Live S e.1 ∨ ¬ Live S e.2)) by
    ext e; simp only [retainedLayer, mem_filter, mem_univ, true_and]; tauto] at hp
  have hdead := dead_incidence σ hB S j
  change _ ≤ 3 * degM * #(deadLayer S j) at hdead
  have hl := hCh S hS j
  have hf := fwd_bound σ hF hB hMix S j
  have hc : liveCount S j + #(deadLayer S j) = nV := by
    simpa only [liveCount, deadLayer, card_univ, base_card hF] using
      (card_filter_add_card_filter_not (s := (univ : Finset X)) (p := fun x => Live S (x, j)))
  have hmul : 2 * degM * liveCount S j + 2 * degM * #(deadLayer S j) = 2 * degM * nV := by
    rw [← Nat.mul_add, hc]
  have hconst : nV * (5 * (K - 1) + 5 * lam + 2 * degM) =
      5 * ((K - 1) * nV) + 5 * nV * lam + 2 * degM * nV := by ring
  rw [hconst]
  have h13 : 13 * degM * #(deadLayer S j) + 2 * degM * #(deadLayer S j) =
      5 * (3 * degM * #(deadLayer S j)) := by ring
  have hd5 := Nat.mul_le_mul_left 5 hdead
  omega

-- Perform the sum algebra on an abstract index set, without reducing `univ : Finset (Fin s)`.
private lemma sum_layer_bounds {ι : Type*} (J : Finset ι) (L Z3 Z2 D : ι → ℕ) (a b : ℕ)
    (h : ∀ j ∈ J, 5 * L j ≤ 5 * Z3 j + 5 * Z2 j + a + b * D j) :
    5 * (∑ j ∈ J, L j) ≤
      5 * ((∑ j ∈ J, Z3 j) + ∑ j ∈ J, Z2 j) + J.card * a + b * (∑ j ∈ J, D j) := by
  simpa only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul, Nat.mul_add] using
    sum_le_sum h

/-- Lemma 4.13: `(R_MH - D_Z)/N ≤ 2m/5 + (13m/5)β + λ + K - 1`, scaled by `5N`. -/
theorem RMH_bound (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hMix : MixingBound σ.ell)
    (hCh : ChargingBound σ) (S : Finset (V × V)) (hS : IsCover (G σ) S) :
    5 * RMH σ S ≤ 5 * DZ σ S + N * (5 * (K - 1) + 5 * lam + 2 * degM) + 13 * degM * dead S := by
  have hs := sum_layer_bounds (univ : Finset (Fin s))
    (fun j => #(retainedLayer σ S j)) (fun j => #(D3 σ S j))
    (fun j => #(D2 σ S j)) (fun j => #(deadLayer S j))
    (nV * (5 * (K - 1) + 5 * lam + 2 * degM)) (13 * degM)
    (fun j _ => rmh_layer σ hF hB hMix hCh S hS j)
  have hc (a : ℕ) : #(univ : Finset (Fin s)) * (nV * a) = N * a := by
    rw [card_univ, Fintype.card_fin, N]
    ac_rfl
  rw [← rmh_sum σ S, ← dz_sum σ S, ← dead_sum S, hc] at hs
  exact hs

#print axioms fwd_bound
#print axioms dead_incidence
#print axioms RMH_bound

end YusterC4
