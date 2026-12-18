module

public import Brace.Reduction
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Katona's intersection shadow bound via the diagonal evaluation argument.
Work with weights in the kernel of the incidence map. Multiplication by
one linear factor consumes one degree of vanishing moments. -/
open Finset EF
namespace Brace
noncomputable section
variable {m : ℕ} {I : Type} [Fintype I]

private def moment (B : I → PointSet m) (w : I → ℝ) (D : PointSet m) :=
  ∑ i, if D ⊆ B i then w i else 0

private lemma extendMoment (B : I → PointSet m) (w : I → ℝ) (D U : PointSet m) :
    ∑ x ∈ U, moment B w (insert x D) =
      ∑ i, if D ⊆ B i then ((U ∩ B i).card : ℝ) * w i else 0 := by
  unfold moment
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : D ⊆ B i
  · simp only [insert_subset_iff, h, and_true, if_true, ← sum_filter, sum_const,
      nsmul_eq_mul, filter_mem_eq_inter]
  · simp [insert_subset_iff, h]

private lemma lowerMoments {B : I → PointSet m} {w : I → ℝ} {l d : ℕ}
    (uniform : ∀ i, (B i).card = l) (hd : d ≤ l)
    (top : ∀ D : PointSet m, D.card = d → moment B w D = 0) :
    ∀ D, D.card ≤ d → moment B w D = 0 := by
  suffices ∀ k ≤ d, ∀ D : PointSet m, D.card = k → moment B w D = 0 from
    fun D h => this D.card h D rfl
  intro k h
  induction h using Nat.decreasingInduction with
  | self => exact top
  | of_succ k hk ih =>
    intro D hD
    have hs := extendMoment B w D (univ \ D)
    rw [sum_eq_zero (fun x hx => ih (insert x D) (by
      rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hD]))] at hs
    have hz : ((l : ℝ) - D.card) * moment B w D = 0 := by
      refine Eq.trans ?_ hs.symm
      unfold moment
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split
      · rename_i hsub
        have he : (univ \ D) ∩ B i = B i \ D := by ext; simp [and_comm]
        rw [he, card_sdiff_of_subset hsub, uniform, Nat.cast_sub (by omega)]
      · exact mul_zero _
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast (show l ≠ D.card by omega)))

private lemma diagonal {B : I → PointSet m} {w : I → ℝ} {l d : ℕ} (a : I)
    (uniform : ∀ i, (B i).card = l) (inj : Function.Injective B)
    (hd : d ≤ l)
    (support : ∀ i, w i ≠ 0 → l ≤ (B a ∩ B i).card + d)
    (hz : ∀ D : PointSet m, D.card ≤ d → moment B w D = 0) : w a = 0 := by
  classical
  induction d generalizing w with
  | zero =>
    have hs := hz ∅ (le_refl _)
    simp only [moment, empty_subset, if_true] at hs
    rw [sum_eq_single a] at hs
    · exact hs
    · intro i _ hi
      by_contra hn
      have h := support i hn
      have he := eq_of_subset_of_card_le inter_subset_left
        (show (B a).card ≤ (B a ∩ B i).card by rw [uniform]; omega)
      exact hi (inj (eq_of_subset_of_card_le (show B a ⊆ B i from
        he ▸ inter_subset_right) (by rw [uniform, uniform])).symm)
    · simp
  | succ d ih =>
    let c : ℝ := ((l - (d+1) : ℕ) : ℝ)
    let v : I → ℝ := fun i => ((↑(B a ∩ B i).card : ℝ) - c) * w i
    have hv : v a = 0 := by
      apply ih (w := v) (by omega)
      · intro i hi
        have hw : w i ≠ 0 := fun he => hi (by simp [v, he])
        have hs := support i hw
        by_contra hn
        have he : (B a ∩ B i).card = l - (d+1) := by omega
        exact hi (by simp [v, c, he])
      · intro D hD
        have hs := extendMoment B w D (B a)
        rw [sum_eq_zero (fun x _ => hz _ ((card_insert_le x D).trans
          (Nat.succ_le_succ hD)))] at hs
        calc
          moment B v D = (∑ i, if D ⊆ B i then ((B a ∩ B i).card : ℝ) * w i else 0)
              - c * moment B w D := by
            unfold moment
            rw [mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun i _ => ?_
            by_cases h : D ⊆ B i <;> simp [v, h, sub_mul]
          _ = 0 := by rw [← hs, hz D (by omega), mul_zero, sub_zero]
    simp only [v, inter_self, uniform] at hv
    exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr (by
      unfold c
      exact_mod_cast (show l ≠ l - (d+1) by omega)))

omit [Fintype I] in
/-- Elementary elimination, pivoting on the first column with a nonzero entry. -/
private theorem independent_rows {J : Type} (rows : Finset I) (cols : Finset J)
    (a : I → J → ℝ)
    (ker : ∀ w : I → ℝ, (∀ j ∈ cols, ∑ i ∈ rows, w i * a i j = 0) →
      ∀ i ∈ rows, w i = 0) : rows.card ≤ cols.card := by
  classical
  induction cols using Finset.induction_on generalizing rows a with
  | empty =>
    have he : rows = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      one_ne_zero (ker (fun _ => 1) (by simp) i hi)
    simp [he]
  | @insert j cols hj ih =>
    rw [card_insert_of_notMem hj]
    by_cases pivot : ∃ i ∈ rows, a i j ≠ 0
    case neg =>
      refine Nat.le_succ_of_le (ih rows a ?_)
      intro w hw
      apply ker w
      intro k hk
      rcases mem_insert.mp hk with rfl|h
      · exact sum_eq_zero fun i hi => by
          rw [show a i k = 0 from Classical.byContradiction fun e => pivot ⟨i,hi,e⟩,mul_zero]
      exact hw _ h
    obtain ⟨t,ht,htj⟩ := pivot
    rw [← card_erase_add_one ht]
    apply Nat.succ_le_succ
    let R := rows.erase t
    apply ih R (fun i k => a i k - a i j / a t j * a t k)
    intro w hw
    let d := ∑ i ∈ R, w i * (a i j / a t j)
    let v (i : I) := if i = t then -d else w i
    have e (k) : ∑ i ∈ rows, v i * a i k =
        ∑ i ∈ R, w i * (a i k - a i j / a t j * a t k) := by
      rw [← add_sum_erase rows _ ht]
      have ve : v t = -d := if_pos rfl
      rw [ve,neg_mul,neg_add_eq_sub]
      unfold d
      rw [sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have vi : v i = w i := if_neg (mem_erase.mp hi).1
      rw [vi,mul_sub,mul_assoc]
    have kv : ∀ i ∈ rows, v i = 0 := by
      apply ker
      intro k hk
      rw [e]
      rcases mem_insert.mp hk with rfl|h
      · simp [div_mul_cancel₀ _ htj]
      exact hw _ h
    intro i hi
    simpa [v,(mem_erase.mp hi).1] using kv i (mem_erase.mp hi).2

/-- The incidence matrix on the d-shadow has independent rows whenever
any two l-sets share at least l-d elements. The index type can be empty. -/
theorem shadowRank {B : I → PointSet m} {l d : ℕ} (S : Family m)
    (uniform : ∀ i, (B i).card = l) (inj : Function.Injective B)
    (hd : d ≤ l) (meet : ∀ i j, l ≤ (B i ∩ B j).card + d)
    (shadow : ∀ i, ∀ D : PointSet m, D.card = d → D ⊆ B i → D ∈ S) :
    Fintype.card I ≤ S.card := by
  classical
  rw [← card_univ]
  apply independent_rows univ S (fun i D => if D ⊆ B i then 1 else 0)
  intro w hw a _
  apply diagonal a uniform inj hd (fun i _ => meet a i)
  apply lowerMoments uniform hd
  intro D hD
  by_cases hs : D ∈ S
  · simpa [moment,mul_ite] using hw D hs
  exact sum_eq_zero fun i _ => if_neg fun h => hs (shadow i D hD h)

def layer (H : Family m) (U : PointSet m) (k : ℕ) : Family m :=
  H.filter fun X => X ⊆ U ∧ X.card = k

/-- Reflection inside any restriction, without changing the label type. -/
theorem reflectedCount {H : Family m} {s k : ℕ} (inc : Up H) (pair : ∀ X ∈ H, ∀ Y ∈ H, s ≤ (X ∩ Y).card)
    (U : PointSet m) (hk : 2*k ≤ U.card+s) :
    (layer H U k).card ≤ (layer H U (U.card+s-k)).card := by
  classical
  let A := layer H U k
  by_cases ha : A.Nonempty
  swap
  · change A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ha, card_empty]
    exact Nat.zero_le _
  have info (i : ↥A) : i.val ∈ H ∧ i.val ⊆ U ∧ i.val.card = k :=
    mem_filter.mp i.property
  obtain ⟨X,hX⟩ := ha
  obtain ⟨hx,hsub,hcard⟩ := info ⟨X,hX⟩
  have sk := pair _ hx _ hx
  rw [inter_self, hcard] at sk
  have ku : k ≤ U.card := hcard ▸ card_le_card hsub
  let B : ↥A → PointSet m := fun i => U \ i.val
  let S := (layer H U (U.card+s-k)).image (fun Y => U \ Y)
  suffices Fintype.card (↥A) ≤ S.card by
    rw [Fintype.card_coe] at this
    exact this.trans card_image_le
  apply shadowRank (B := B) (l := U.card-k) (d := k-s)
  · intro i
    rw [show B i = U \ i.val from rfl, card_sdiff_of_subset (info i).2.1, (info i).2.2]
  · intro i j hij
    have he := congrArg (fun Y => U \ Y) hij
    change U \ (U \ i.val) = U \ (U \ j.val) at he
    rw [Finset.sdiff_sdiff_eq_self (info i).2.1, Finset.sdiff_sdiff_eq_self (info j).2.1] at he
    exact Subtype.ext he
  · omega
  · intro i j
    obtain ⟨hi,si,ci⟩ := info i
    obtain ⟨hj,sj,cj⟩ := info j
    have he : B i ∩ B j = U \ (i.val ∪ j.val) := by
      ext x
      simp only [B, mem_sdiff, mem_inter, mem_union]
      tauto
    rw [he, card_sdiff_of_subset (union_subset si sj)]
    have hUnion := card_union_add_card_inter i.val j.val
    have := pair _ hi _ hj
    omega
  · intro i D cd sub
    obtain ⟨hi,si,ci⟩ := info i
    have du : D ⊆ U := sub.trans sdiff_subset
    refine mem_image.mpr ⟨U \ D, mem_filter.mpr ⟨inc _ hi _ ?_, sdiff_subset, ?_⟩,
      Finset.sdiff_sdiff_eq_self du⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨si hx, fun h => (mem_sdiff.mp (sub h)).2 hx⟩
    · rw [card_sdiff_of_subset du]
      omega
end

variable {s : ℕ} {H : Family m}

theorem pairedSum (inc : Up H) (pair : ∀ X ∈ H, ∀ Y ∈ H, s ≤ (X ∩ Y).card)
    (U : PointSet m) (f : ℕ → ℝ)
    (test : ∀ k, s ≤ k → 2*k ≤ U.card+s →
      f k ≤ 0 ∧ f (U.card+s-k) = -f k) :
    0 ≤ ∑ X ∈ H with X ⊆ U, f X.card := by
  let a := fun k => (layer H U k).card
  let g := fun k => (a k : ℝ) * f k
  have low (k : ℕ) (hk : 2*k ≤ U.card+s) : 0 ≤ g k + g (U.card+s-k) := by
    by_cases h : s ≤ k
    · obtain ⟨hf,he⟩ := test k h hk
      have hc : (a k : ℝ) ≤ a (U.card+s-k) := by
        exact_mod_cast reflectedCount inc pair U hk
      unfold g
      rw [he, mul_neg, ← sub_eq_add_neg, ← sub_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc) hf
    have empty (j : ℕ) (hj : j < s ∨ U.card < j) : layer H U j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hX,hu,hc⟩ := mem_filter.mp hx
      have hs := pair X hX X hX
      rw [inter_self] at hs
      have := card_le_card hu
      omega
    simp [g,a,empty k (by omega),empty (U.card+s-k) (by omega)]
  have both : 0 ≤ ∑ k ∈ range (U.card+s+1), (g k + g (U.card+s+1-1-k)) := by
    apply sum_nonneg
    intro k hk
    rw [mem_range] at hk
    rw [Nat.add_sub_cancel]
    by_cases h : 2*k ≤ U.card+s
    · exact low k h
    rw [add_comm]
    simpa only [Nat.sub_sub_self (show k ≤ U.card+s by omega)] using
      low (U.card+s-k) (by omega)
  rw [sum_add_distrib, sum_range_reflect] at both
  have map : ∀ X ∈ H.filter (fun X => X ⊆ U), X.card ∈ range (U.card+s+1) := by
    intro X hX
    have := card_le_card (mem_filter.mp hX).2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to' map f]
  simp only [sum_const, nsmul_eq_mul, filter_filter]
  change 0 ≤ ∑ k ∈ range (U.card+s+1), g k
  linarith

end Brace
