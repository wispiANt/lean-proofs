module

public import Joined.First45.Bad
public import Joined.LastStretch.State

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The mixed-size deletion estimate (8.3). All monitored sizes and the removal
size are bounded by the same row size. The density loss is measured about
the original mean. -/
theorem star_removal_variance {V : Finset ℕ} {a b d r : ℕ}
    (hr : 2 ≤ r) (hd : 0 < d) (hsize : r * d ≤ V.card)
    (ha : a ≤ d) (hb : b ≤ d) {F : Finset ℕ → ℝ}
    (h0 : ∀ A, 0 ≤ F A) (h1 : ∀ A, F A ≤ 1) :
    ((r : ℝ) - 1)^2 *
      avg V b (fun B => (avg (V \ B) a F - avg V a F)^2) ≤ avg V a F := by
  have hsize' : (r : ℝ) * d ≤ V.card := by exact_mod_cast hsize
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have ha' : (a : ℝ) ≤ d := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ d := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdSize : (2 : ℝ) * d ≤ V.card := by
    exact (mul_le_mul_of_nonneg_right hr' hd'.le).trans hsize'
  have hsum : a + b ≤ V.card := by
    exact_mod_cast (show (a : ℝ) + b ≤ V.card by linarith)
  have haV : a < V.card := by exact_mod_cast (show (a : ℝ) < V.card by linarith)
  refine dev hsum haV ?_ h0 h1
  have hr0 : 0 ≤ (r : ℝ) - 1 := by linarith
  have haV' : ((r : ℝ) - 1) * a ≤ V.card - a := by
    have h : (r : ℝ) * a ≤ V.card :=
      (mul_le_mul_of_nonneg_left ha' (by positivity)).trans hsize'
    linarith
  have hbV' : ((r : ℝ) - 1) * b ≤ V.card - b := by
    have h : (r : ℝ) * b ≤ V.card :=
      (mul_le_mul_of_nonneg_left hb' (by positivity)).trans hsize'
    linarith
  calc
    _ = (((r : ℝ) - 1) * a) * (((r : ℝ) - 1) * b) := by ring
    _ ≤ _ := mul_le_mul haV' hbV' (by positivity)
      ((mul_nonneg hr0 (Nat.cast_nonneg _)).trans haV')

/-- Conditioning on the removed row lying in a smaller population costs at
most the inverse of the surviving fraction. This version uses the union-bound
lower bound on that fraction, as in first45's `avg_subset`. -/
theorem star_conditioning {V U : Finset ℕ} {b : ℕ} (hU : U ⊆ V)
    (hb : b ≤ U.card) (hsize : ((V.card - U.card : ℕ) : ℝ) * b / V.card ≤ 1 / 2)
    {f : Finset ℕ → ℝ} (hf : ∀ A, 0 ≤ f A) :
    avg U b f ≤ 2 * avg V b f := by
  have hcard := card_le_card hU
  have h₀ := First45.choose_avoid V.card b (V.card - U.card) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hcard] at h₀
  have hcount : (V.card.choose b : ℝ) / 2 ≤ U.card.choose b := by
    have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ≤ 1 - ((V.card - U.card : ℕ) : ℝ) * b / V.card by linarith)
      (Nat.cast_nonneg (V.card.choose b))
    linarith [h.trans h₀]
  have hs : ∑ A ∈ U.powersetCard b, f A ≤ ∑ A ∈ V.powersetCard b, f A :=
    sum_le_sum_of_subset_of_nonneg (powersetCard_mono hU) fun A _ _ => hf A
  have hs0 : 0 ≤ ∑ A ∈ V.powersetCard b, f A := sum_nonneg fun A _ => hf A
  have hp := choose_pos' (hb.trans hcard)
  have hp' := choose_pos' hb
  unfold avg
  rw [← mul_div_assoc, div_le_div_iff₀ hp' hp]
  calc
    _ ≤ (∑ A ∈ V.powersetCard b, f A) * V.card.choose b :=
      mul_le_mul_of_nonneg_right hs hp.le
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hcount hs0
      nlinarith only [h]

/-- A simultaneously passing candidate exists whenever the candidate failure
and the tracked squared-error budgets sum to strictly less than one. The
threshold can differ between the monitored statistics. -/
theorem star_select_tracked {V : Finset ℕ} {b m : ℕ} (hb : b ≤ V.card)
    (G : Finset ℕ → Prop) (X : Fin m → Finset ℕ → ℝ)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (e : Fin m → ℝ)
    (he : ∀ i, avg V b (fun B => (X i B)^2) ≤ e i)
    (hbudget : avg V b (ms (fun _ : Unit => G) ()) + ∑ i, e i / (t i)^2 < 1) :
    ∃ B ⊆ V, B.card = b ∧ G B ∧ ∀ i, |X i B| ≤ t i := by
  classical
  let cost (B : Finset ℕ) := ms (fun _ : Unit => G) () B + ∑ i, (X i B)^2 / (t i)^2
  have hc : avg V b cost ≤ avg V b (ms (fun _ : Unit => G) ()) + ∑ i, e i / (t i)^2 := by
    unfold cost
    rw [avg_add, avg_sum]
    apply add_le_add_right
    apply sum_le_sum
    intro i _
    simp only [div_eq_mul_inv]
    rw [avg_mul_right]
    exact mul_le_mul_of_nonneg_right (he i) (by positivity)
  obtain ⟨B, hBV, hB, hcost⟩ := exists_le_avg hb hc
  have hlt : cost B < 1 := hcost.trans_lt hbudget
  have hs : 0 ≤ ∑ i, (X i B)^2 / (t i)^2 := sum_nonneg fun _ _ => by positivity
  have hGB : G B := ms_lt (show ms (fun _ : Unit => G) () B < 1 by
    dsimp [cost] at hlt
    linarith)
  refine ⟨B, hBV, hB, hGB, fun i => ?_⟩
  by_contra! hi
  have hlarge : 1 ≤ (X i B)^2 / (t i)^2 := by
    rw [le_div_iff₀ (pow_pos (ht i) 2), one_mul, ← sq_abs (X i B)]
    exact pow_le_pow_left₀ (ht i).le hi.le _
  have hterm := single_le_sum (f := fun i => (X i B)^2 / (t i)^2)
    (fun j _ => by positivity) (mem_univ i)
  dsimp [cost] at hlt
  linarith [ms_nonneg (D := fun _ : Unit => G) () B]

end Window.Recover

namespace Window.Recover

/-- Iteration of the selection step. The input to the step is the union of all
rows already selected. Each statistic has its own deterministic error budget. -/
theorem star_iterate_discrepancy {U : Finset ℕ} {b N m : ℕ}
    (G : Finset ℕ → Prop) (F : Fin m → Finset ℕ → ℝ)
    (dist : Fin m → ℝ → ℝ → ℝ)
    (hzero : ∀ j x, dist j x x = 0)
    (htriangle : ∀ j x y z, dist j x z ≤ dist j x y + dist j y z)
    (e : Fin m → ℝ)
    (hstep : ∀ i < N, ∀ R ⊆ U, R.card = i * b →
      (∀ j, dist j (F j R) (F j ∅) ≤ i * e j) →
      ∃ B ⊆ U \ R, B.card = b ∧ G B ∧
        ∀ j, dist j (F j (B ∪ R)) (F j R) ≤ e j) :
    ∃ A : Fin N → Finset ℕ,
      (∀ i, A i ⊆ U ∧ (A i).card = b ∧ G (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ j, dist j (F j (univ.biUnion A)) (F j ∅) ≤ N * e j := by
  classical
  suffices aux : ∀ i ≤ N, ∃ A : Fin i → Finset ℕ,
      (∀ j, A j ⊆ U ∧ (A j).card = b ∧ G (A j)) ∧
      Pairwise (fun j k => Disjoint (A j) (A k)) ∧
      ∀ j, dist j (F j (univ.biUnion A)) (F j ∅) ≤ i * e j by
    exact aux N le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun j => j.elim0, ?_, ?_⟩
    · intro j; fin_cases j
    · intro j
      have h : (univ : Finset (Fin 0)) = ∅ := by ext x; exact x.elim0
      simp [hzero]
  | succ i ih =>
    intro hi
    obtain ⟨A, hA, hpair, hbound⟩ := ih (Nat.le_of_succ_le hi)
    let R := univ.biUnion A
    have hRU : R ⊆ U := biUnion_subset.mpr (fun j _ => (hA j).1)
    have hcard : R.card = i*b := by
      unfold R
      rw [card_biUnion (fun x _ y _ h => hpair h)]
      rw [sum_congr rfl (fun j _ => (hA j).2.1)]
      simp
    obtain ⟨B, hB, hBc, hBG, herr⟩ := hstep i hi R hRU hcard hbound
    have hBA (j : Fin i) : Disjoint B (A j) :=
      sdiff_disjoint.mono hB (subset_biUnion_of_mem A (mem_univ j))
    have hUnion : univ.biUnion (Fin.cons B A) = B ∪ R := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_union, R]
      constructor
      · rintro ⟨j, hj⟩
        exact Fin.cases (fun h => Or.inl (by simpa using h))
          (fun j h => Or.inr ⟨j, by simpa using h⟩) j hj
      · rintro (h | ⟨j, h⟩)
        · exact ⟨0, by simpa using h⟩
        · exact ⟨j.succ, by simpa using h⟩
    refine ⟨Fin.cons B A, ?_, ?_, ?_⟩
    · intro j
      exact Fin.cases (by simpa using ⟨hB.trans sdiff_subset, hBc, hBG⟩)
        (fun j => by simpa using hA j) j
    · intro j k hjk
      revert k
      refine Fin.cases ?_ (fun j => ?_) j
      · intro k
        exact Fin.cases (fun h => (h rfl).elim) (fun k _ => by simpa using hBA k) k
      · intro k
        exact Fin.cases (fun _ => by simpa using (hBA j).symm)
          (fun k h => by simpa using hpair (fun e => h (congrArg Fin.succ e))) k
    · intro j
      rw [hUnion]
      calc
        _ ≤ dist j (F j (B ∪ R)) (F j R) + dist j (F j R) (F j ∅) := htriangle _ _ _ _
        _ ≤ e j + i * e j := add_le_add (herr j) (hbound j)
        _ = _ := by push_cast; ring

/-- The symmetric-error specialization for dense tracking. -/
theorem star_iterate_removals {U : Finset ℕ} {b N m : ℕ}
    (G : Finset ℕ → Prop) (F : Fin m → Finset ℕ → ℝ)
    (e : Fin m → ℝ)
    (hstep : ∀ i < N, ∀ R ⊆ U, R.card = i * b →
      (∀ j, |F j R - F j ∅| ≤ i * e j) →
      ∃ B ⊆ U \ R, B.card = b ∧ G B ∧
        ∀ j, |F j (B ∪ R) - F j R| ≤ e j) :
    ∃ A : Fin N → Finset ℕ,
      (∀ i, A i ⊆ U ∧ (A i).card = b ∧ G (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ j, |F j (univ.biUnion A) - F j ∅| ≤ N * e j :=
  star_iterate_discrepancy G F (fun _ x y => |x-y|)
    (fun _ x => by simp) (fun _ => abs_sub_le) e hstep

end Window.Recover
