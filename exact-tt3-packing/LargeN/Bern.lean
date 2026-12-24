module

public import LargeN.Interfaces

@[expose] public section

/-! # Random subsets: basic facts on `bern` and Chebyshev bounds -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {p : ℝ} {S : Finset V}

lemma bern_weight_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b : ℕ) : 0 ≤ p ^ a * (1 - p) ^ b :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)

lemma bern_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : Finset V → Prop) : 0 ≤ bern p S E :=
  sum_nonneg fun _ _ => bern_weight_nonneg h0 h1 _ _

lemma bern_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {E E' : Finset V → Prop}
    (h : ∀ U ⊆ S, E U → E' U) : bern p S E ≤ bern p S E' := by
  refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_)
    fun _ _ _ => bern_weight_nonneg h0 h1 _ _
  rw [mem_filter, mem_powerset] at hU ⊢
  exact ⟨hU.1, h U hU.1 hU.2⟩

/-- Union bound. -/
lemma bern_or_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (E E' : Finset V → Prop) :
    bern p S (fun U => E U ∨ E' U) ≤ bern p S E + bern p S E' := by
  unfold bern
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  have := bern_weight_nonneg h0 h1 #U (#S - #U)
  by_cases a : E U <;> by_cases b : E' U <;> simp [a, b, this]

lemma bern_univ : bern p S (fun _ => True) = 1 := by
  unfold bern
  rw [filter_true, sum_pow_mul_eq_add_pow]; simp

lemma bern_superset {Q : Finset V} (hQ : Q ⊆ S) (E : Finset V → Prop) :
    bern p S (fun U => Q ⊆ U ∧ E (U \ Q)) = p ^ #Q * bern p (S \ Q) E := by
  unfold bern
  rw [mul_sum]
  refine sum_nbij' (fun U => U \ Q) (fun W => W ∪ Q) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    simp only [mem_filter, mem_powerset] at hU ⊢
    exact ⟨sdiff_subset_sdiff hU.1 le_rfl, hU.2.2⟩
  · intro W hW
    simp only [mem_filter, mem_powerset] at hW ⊢
    have d : Disjoint W Q := disjoint_of_subset_left hW.1 sdiff_disjoint
    refine ⟨union_subset (hW.1.trans sdiff_subset) hQ, subset_union_right, ?_⟩
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint d]; exact hW.2
  · intro U hU
    simp only [mem_filter, mem_powerset] at hU
    exact sdiff_union_of_subset hU.2.1
  · intro W hW
    simp only [mem_filter, mem_powerset] at hW
    have d : Disjoint W Q := disjoint_of_subset_left hW.1 sdiff_disjoint
    simp only [union_sdiff_right, sdiff_eq_self_of_disjoint d]
  · intro U hU
    simp only [mem_filter, mem_powerset] at hU
    have a := card_sdiff_add_card_eq_card hU.2.1
    have b := card_sdiff_add_card_eq_card hQ
    have e : #(S \ Q) - #(U \ Q) = #S - #U := by omega
    rw [e, ← mul_assoc, ← pow_add, add_comm, a]

/-- Markov's inequality. -/
lemma bern_markov (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : Finset V → ℝ} (hf : ∀ U ⊆ S, 0 ≤ f U)
    {t : ℝ} (ht : 0 < t) : bern p S (fun U => t ≤ f U) ≤
      (∑ U ∈ S.powerset, p ^ #U * (1 - p) ^ (#S - #U) * f U) / t := by
  unfold bern
  rw [le_div_iff₀ ht, sum_filter, sum_mul]
  refine sum_le_sum fun U hU => ?_
  have w := bern_weight_nonneg h0 h1 #U (#S - #U)
  split_ifs with a
  · exact mul_le_mul_of_nonneg_left a w
  · rw [zero_mul]; exact mul_nonneg w (hf U (mem_powerset.1 hU))

/-- Expectation of the indicator of `Q ⊆ U`. -/
lemma bern_sum_ind {Q : Finset V} (hQ : Q ⊆ S) :
    ∑ U ∈ S.powerset, p ^ #U * (1 - p) ^ (#S - #U) * (if Q ⊆ U then (1 : ℝ) else 0) =
      p ^ #Q := by
  have h := bern_superset (p := p) hQ (fun _ => True)
  rw [bern_univ, mul_one] at h
  rw [← h, bern, sum_filter]
  exact sum_congr rfl fun U _ => by simp

/-- Variance of the number of sets `Q i ⊆ U`. -/
lemma bern_variance {ι : Type} (B : Finset ι) (Q : ι → Finset V) (k : ℕ)
    (hQ : ∀ i ∈ B, Q i ⊆ S ∧ #(Q i) = k) :
    ∑ U ∈ S.powerset, p ^ #U * (1 - p) ^ (#S - #U) *
      ((#{i ∈ B | Q i ⊆ U} : ℝ) - p ^ k * #B) ^ 2 =
    ∑ i ∈ B, ∑ j ∈ B, (p ^ #(Q i ∪ Q j) - p ^ (2 * k)) := by
  have e : ∀ U : Finset V, ((#{i ∈ B | Q i ⊆ U} : ℝ) - p ^ k * #B) ^ 2 =
      ∑ i ∈ B, ∑ j ∈ B, ((if Q i ∪ Q j ⊆ U then (1 : ℝ) else 0)
        - p ^ k * (if Q i ⊆ U then 1 else 0) - p ^ k * (if Q j ⊆ U then 1 else 0)
        + p ^ (2 * k) * (if ∅ ⊆ U then 1 else 0)) := by
    intro U
    have : (#{i ∈ B | Q i ⊆ U} : ℝ) - p ^ k * #B =
        ∑ i ∈ B, ((if Q i ⊆ U then (1 : ℝ) else 0) - p ^ k) := by
      rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_comm (#B : ℝ)]
    rw [this, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases a : Q i ⊆ U <;> by_cases b : Q j ⊆ U <;> simp [union_subset_iff, a, b] <;> ring
  simp_rw [e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨a, a'⟩ := hQ i hi
  obtain ⟨b, b'⟩ := hQ j hj
  have h1 := bern_sum_ind (p := p) (union_subset a b)
  have h2 := bern_sum_ind (p := p) a
  have h3 := bern_sum_ind (p := p) b
  have h4 := bern_sum_ind (p := p) (empty_subset S)
  rw [a'] at h2
  rw [b'] at h3
  rw [card_empty, pow_zero] at h4
  let w := fun U : Finset V => p ^ #U * (1 - p) ^ (#S - #U)
  calc _ = (∑ U ∈ S.powerset, w U * (if Q i ∪ Q j ⊆ U then (1 : ℝ) else 0)) -
          p ^ k * (∑ U ∈ S.powerset, w U * (if Q i ⊆ U then (1 : ℝ) else 0)) -
          p ^ k * (∑ U ∈ S.powerset, w U * (if Q j ⊆ U then (1 : ℝ) else 0)) +
          p ^ (2 * k) * (∑ U ∈ S.powerset, w U * (if ∅ ⊆ U then (1 : ℝ) else 0)) := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun U _ => by ring
    _ = _ := by rw [h1, h2, h3, h4]; ring

/-- Chebyshev's inequality. -/
lemma bern_chebyshev (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Finset V → ℝ) {t v : ℝ} (ht : 0 < t)
    (hv : ∑ U ∈ S.powerset, p ^ #U * (1 - p) ^ (#S - #U) * f U ^ 2 ≤ v) :
    bern p S (fun U => t ≤ |f U|) ≤ v / t ^ 2 := by
  refine (bern_mono h0 h1 (E' := fun U => t ^ 2 ≤ f U ^ 2) fun U _ h => ?_).trans
    ((bern_markov h0 h1 (fun U _ => sq_nonneg (f U)) (by positivity)).trans (by gcongr))
  rw [← sq_abs (f U)]; gcongr

/-- Covariance of two ordered pairs. -/
lemma bern_cov_pair (h0 : 0 ≤ p) (h1 : p ≤ 1) {a b c d : V} (n : a ≠ b) (m : c ≠ d) :
    p ^ #(({a, b} : Finset V) ∪ {c, d}) - p ^ 4 ≤
      p ^ 2 * ((if (c, d) = (a, b) then 1 else 0) + (if (c, d) = (b, a) then 1 else 0)) +
      p ^ 3 * (((if c = a then 1 else 0) + (if c = b then 1 else 0)) +
        ((if d = a then 1 else 0) + (if d = b then 1 else 0))) := by
  have p2 : 0 ≤ p ^ 2 := by positivity
  have p3 : 0 ≤ p ^ 3 := by positivity
  have p4 : 0 ≤ p ^ 4 := by positivity
  have two : p ^ #(({a, b} : Finset V) ∪ {c, d}) ≤ p ^ 2 :=
    pow_le_pow_of_le_one h0 h1 ((card_pair n).symm.le.trans (card_le_card subset_union_left))
  have three : ∀ x ∈ ({c, d} : Finset V), x ≠ a → x ≠ b →
      p ^ #(({a, b} : Finset V) ∪ {c, d}) ≤ p ^ 3 := fun x hx xa xb => by
    refine pow_le_pow_of_le_one h0 h1 ?_
    have : #({x, a, b} : Finset V) = 3 := card_eq_three.2 ⟨x, a, b, xa, xb, n, rfl⟩
    rw [← this]
    refine card_le_card (insert_subset (mem_union_right _ hx) subset_union_left)
  by_cases ca : c = a
  · by_cases db : d = b
    · generalize p ^ #(({a, b} : Finset V) ∪ {c, d}) = K at *; subst ca db; simp [n, n.symm]; nlinarith
    · have := three d (by simp) (fun e => m (ca.trans e.symm)) db
      generalize p ^ #(({a, b} : Finset V) ∪ {c, d}) = K at *; subst ca; simp [n, db, m.symm]; linarith
  · by_cases cb : c = b
    · by_cases da : d = a
      · generalize p ^ #(({a, b} : Finset V) ∪ {c, d}) = K at *; subst cb da; simp [n, n.symm]; nlinarith
      · have := three d (by simp) da (fun e => m (cb.trans e.symm))
        generalize p ^ #(({a, b} : Finset V) ∪ {c, d}) = K at *; subst cb; simp [ca, da, m.symm]; linarith
    · have := three c (by simp) ca cb
      by_cases da : d = a
      · generalize p ^ #(({a, b} : Finset V) ∪ {c, d}) = K at *; subst da; simp [ca, cb, n]; linarith
      · by_cases db : d = b
        · generalize p ^ #(({a, b} : Finset V) ∪ {c, d}) = K at *; subst db; simp [ca, cb, da]; linarith
        · have : #(({a, b} : Finset V) ∪ {c, d}) = 4 := by
            rw [card_union_of_disjoint, card_pair n, card_pair m]
            simp [ca, cb, da, db]
          rw [this]; simp [ca, cb, da, db]

/-- Sum of the covariances with a fixed ordered pair. -/
lemma bern_cov_row (h0 : 0 ≤ p) (h1 : p ≤ 1) {B : Finset (V × V)} (hB : B ⊆ S.offDiag)
    {q : V × V} (hq : q ∈ B) :
    ∑ r ∈ B, (p ^ #(({q.1, q.2} : Finset V) ∪ {r.1, r.2}) - p ^ (2 * 2)) ≤
      2 * p ^ 2 + 4 * p ^ 3 * #S := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb, n⟩ := mem_offDiag.1 (hB hq)
  dsimp only at ha hb n ⊢
  have p2 : 0 ≤ p ^ 2 := by positivity
  have p3 : 0 ≤ p ^ 3 := by positivity
  calc _ ≤ ∑ r ∈ B, (p ^ 2 * ((if (r.1, r.2) = (a, b) then 1 else 0) +
          (if (r.1, r.2) = (b, a) then 1 else 0)) +
        p ^ 3 * (((if r.1 = a then 1 else 0) + (if r.1 = b then 1 else 0)) +
          ((if r.2 = a then 1 else 0) + (if r.2 = b then 1 else 0)))) :=
        sum_le_sum fun r hr => bern_cov_pair h0 h1 n (mem_offDiag.1 (hB hr)).2.2
    _ ≤ ∑ r ∈ S ×ˢ S, (p ^ 2 * ((if (r.1, r.2) = (a, b) then 1 else 0) +
          (if (r.1, r.2) = (b, a) then 1 else 0)) +
        p ^ 3 * (((if r.1 = a then 1 else 0) + (if r.1 = b then 1 else 0)) +
          ((if r.2 = a then 1 else 0) + (if r.2 = b then 1 else 0)))) := by
        refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => by positivity
        have := mem_offDiag.1 (hB hr)
        exact mem_product.2 ⟨this.1, this.2.1⟩
    _ = _ := by
        have e1 : ∑ r ∈ S ×ˢ S, (if (r.1, r.2) = (a, b) then (1 : ℝ) else 0) = 1 := by
          simp [ha, hb]
        have e2 : ∑ r ∈ S ×ˢ S, (if (r.1, r.2) = (b, a) then (1 : ℝ) else 0) = 1 := by
          simp [ha, hb]
        have e3 : ∀ x ∈ S, ∑ r ∈ S ×ˢ S, (if r.1 = x then (1 : ℝ) else 0) = #S := by
          intro x hx; rw [sum_product_right]; simp [hx]
        have e4 : ∀ x ∈ S, ∑ r ∈ S ×ˢ S, (if r.2 = x then (1 : ℝ) else 0) = #S := by
          intro x hx; rw [sum_product]; simp [hx]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        simp only [sum_add_distrib]
        rw [e1, e2, e3 a ha, e3 b hb, e4 a ha, e4 b hb]; ring

/-- Chebyshev bounds for chosen vertices and chosen ordered pairs. -/
theorem bernMoments : BernStmt := by
  intro V S p t h0 h1 ht
  constructor
  · intro C hC
    refine bern_chebyshev h0 h1 (fun U => (#(C ∩ U) : ℝ) - p * #C) ht ?_
    have h := bern_variance (p := p) (S := S) C (fun v => {v}) 1
      fun v hv => ⟨singleton_subset_iff.2 (hC hv), card_singleton v⟩
    simp only [singleton_subset_iff, filter_mem_eq_inter, pow_one] at h
    rw [h]
    calc _ ≤ ∑ v ∈ C, ∑ w ∈ C, (if v = w then p else 0) := by
          refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
          split_ifs with e
          · subst e; simp; positivity
          · rw [singleton_union, card_pair e]; simp
      _ = p * #C := by simp [mul_comm]
      _ ≤ p * #S := by gcongr
  · intro B hB
    refine bern_chebyshev h0 h1
      (fun U => (#{q ∈ B | q.1 ∈ U ∧ q.2 ∈ U} : ℝ) - p ^ 2 * #B) ht ?_
    have h := bern_variance (p := p) (S := S) B (fun q => {q.1, q.2}) 2 fun q hq => by
      have := mem_offDiag.1 (hB hq)
      exact ⟨by simp [insert_subset_iff, this.1, this.2.1], card_pair this.2.2⟩
    simp only [insert_subset_iff, singleton_subset_iff] at h
    rw [h]
    have hc : (#B : ℝ) ≤ #S ^ 2 := by
      have := card_le_card hB
      rw [offDiag_card] at this
      have : #B ≤ #S ^ 2 := by rw [sq]; omega
      exact_mod_cast this
    calc _ ≤ ∑ _q ∈ B, (2 * p ^ 2 + 4 * p ^ 3 * #S) :=
          sum_le_sum fun q hq => bern_cov_row h0 h1 hB hq
      _ = #B * (2 * p ^ 2 + 4 * p ^ 3 * #S) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ #S ^ 2 * (2 * p ^ 2 + 4 * p ^ 3 * #S) := by gcongr
      _ = _ := by ring

end LargeN
