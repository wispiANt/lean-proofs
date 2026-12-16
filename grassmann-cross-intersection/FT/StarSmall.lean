module

public import FT.Family

@[expose] public section

/-! The small-rank star estimate. Expose one direction at a time, counting test
spaces in V itself. We use a geometric-series bound up to the penultimate
direction and then retain the multiplicative bound for the last direction. -/

noncomputable section
open Module Finset
open scoped Classical

namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k l t : ℕ} {P : Gr K V 1}

namespace StarSmall

def avoid (l : ℕ) (P : Gr K V 1) (T : Submodule K V) : Finset (Gr K V l) :=
  (neighbors l T).filter fun A => P.val ≤ A.val

@[simp] lemma mem_avoid {T : Submodule K V} {A : Gr K V l} :
    A ∈ avoid l P T ↔ Disjoint T A.val ∧ P.val ≤ A.val := by simp [avoid, neighbors]

lemma row (T : Gr K V t) (A : Gr K V l) (hd : Disjoint T.val A.val) :
    (∑ X : Gr K V 1, if ¬ X.val ≤ T.val ⊔ A.val then (1:ℝ) else 0) =
      qnum (Fintype.card K) (finrank K V) - qnum (Fintype.card K) (t + l) := by
  have he := points_sum (T.val ⊔ A.val)
  rw [Rigid.sup_dim hd,T.property,A.property] at he
  have ht := points_sum (⊤ : Submodule K V)
  rw [finrank_top] at ht
  rw [← he, ← ht, ← sum_sub_distrib]
  apply sum_congr rfl
  intro X _
  by_cases hx : X.val ≤ T.val ⊔ A.val <;> simp [hx]

lemma col (T : Gr K V t) (U : Gr K V (t+1)) (hu : Disjoint U.val P.val)
    (l : ℕ) (X : Gr K V 1) :
    (∑ A ∈ avoid l P T.val, if ¬ X.val ≤ T.val ⊔ A.val then (1:ℝ) else 0) ≤
    (avoid l P U.val).card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  let S := {A ∈ avoid l P T.val | ¬ X.val ≤ T.val ⊔ A.val}
  by_cases hS : S.Nonempty
  · have good (A : Gr K V l) (ha : A ∈ S) :
        Disjoint (T.val ⊔ X.val) A.val ∧ P.val ≤ A.val := by
      simp only [S, mem_filter, mem_avoid] at ha
      obtain ⟨⟨hd,hp⟩,hx⟩ := ha
      have ht : ¬X.val ≤ T.val := fun h => hx (h.trans le_sup_left)
      refine ⟨?_,hp⟩
      rw [disjoint_iff, ← Submodule.finrank_eq_zero]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (T.val ⊔ X.val) A.val
      rw [sup_right_comm, Rigid.join_pt hx, Rigid.sup_dim hd, Rigid.join_pt ht] at h
      omega
    obtain ⟨A,ha⟩ := hS
    have hxt : ¬ X.val ≤ T.val :=
      fun h => (mem_filter.mp ha).2 (h.trans le_sup_left)
    let W : Gr K V (t+1) := ⟨T.val ⊔ X.val, by rw [Rigid.join_pt hxt, T.property]⟩
    have hW : Disjoint W.val P.val := (good A ha).1.mono_right (good A ha).2
    have he : (avoid l P W.val).card = (avoid l P U.val).card :=
      disj_contains_card_eq W U l rfl hW hu
    rw [← he]
    exact card_le_card (fun B hb => mem_avoid.mpr (good B hb))
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hS)).le.trans (Nat.zero_le _)

lemma step (T : Gr K V t) (U : Gr K V (t+1)) (hu : Disjoint U.val P.val) (l : ℕ) :
    (avoid l P T.val).card * (qnum (Fintype.card K) (finrank K V) -
      qnum (Fintype.card K) (t + l)) ≤
      qnum (Fintype.card K) (finrank K V) * (avoid l P U.val).card := by
  calc
    _ = ∑ A ∈ avoid l P T.val, ∑ X : Gr K V 1,
        if ¬ X.val ≤ T.val ⊔ A.val then (1:ℝ) else 0 := by
      rw [sum_congr rfl (fun A hA => row T A (mem_avoid.mp hA).1), sum_const, nsmul_eq_mul]
    _ ≤ ∑ _X : Gr K V 1, ((avoid l P U.val).card : ℝ) := by
      rw [sum_comm]
      exact sum_le_sum (fun X _ => col T U hu l X)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, gr_one_card]

lemma avoid_subset (l : ℕ) (P : Gr K V 1) (T : Submodule K V) : avoid l P T ⊆ star l P.val :=
  fun A hA => (star_iff P A).mpr (mem_avoid.mp hA).2

lemma scaled (T : Gr K V t) (U : Gr K V (t+1)) (hu : Disjoint U.val P.val)
    (hl : 1 ≤ l) (e : ℕ) (he : t + l + e + 1 ≤ finrank K V) :
    ((avoid l P T.val).card - ((avoid l P U.val).card : ℝ)) * 2^(e+1) ≤
      (avoid l P T.val).card := by
  have hq := field_gt_one K
  have hpow : qnum (Fintype.card K) (t+l) * 2^(e+1) ≤
      qnum (Fintype.card K) (finrank K V) := by
    apply le_trans _ (qnum_mono hq (show e+1+(t+l) ≤ finrank K V by omega))
    rw [qnum_add hq (e+1) (t+l), mul_comm]
    exact le_add_of_nonneg_of_le (qnum_pos hq (Nat.succ_pos e)).le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (card_ge_two K) _)
        (qnum_pos hq (by omega)).le)
  have h := step T U hu l
  apply le_of_mul_le_mul_left _ (qnum_pos hq (show 0 < finrank K V by omega))
  have h' := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^(e+1) by positivity)
  linarith only [h',mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) (avoid l P T.val).card)]

lemma preliminary (T : Gr K V t) (hd : Disjoint T.val P.val) (hl : 1 ≤ l)
    (e : ℕ) (he : t+l+e ≤ finrank K V) :
    ((star l P.val).card - ((avoid l P T.val).card : ℝ)) * 2^e < (star l P.val).card := by
  induction t generalizing e with
  | zero =>
    have heq : avoid l P T.val = star l P.val := by
      ext A
      simp [star_iff, Submodule.finrank_eq_zero.mp T.property]
    rw [heq, sub_self, zero_mul]
    exact star_pos P hl (by omega)
  | succ t ih =>
    obtain ⟨R,hR⟩ := Rigid.below T.val (show t ≤ finrank K T.val by rw [T.property]; omega)
    have h := ih R (hd.mono_left hR) (e+1) (by omega)
    have h' := scaled R T hd hl e (by omega)
    have hle : ((avoid l P R.val).card : ℝ) ≤ (star l P.val).card :=
      Nat.cast_le.mpr (card_le_card (avoid_subset _ _ _))
    rw [pow_succ] at h h'
    linarith only [h,h',hle]

lemma quarter (T : Gr K V t) (hd : Disjoint T.val P.val) (hl : 1 ≤ l)
    (he : t+l ≤ finrank K V) :
    ((star l P.val).card : ℝ) / 4 < (avoid l P T.val).card := by
  cases t with
  | zero =>
    have heq : avoid l P T.val = star l P.val := by
      ext A
      simp [star_iff, Submodule.finrank_eq_zero.mp T.property]
    rw [heq]
    linarith [star_pos P hl (by omega)]
  | succ t =>
    obtain ⟨R,hR⟩ := Rigid.below T.val (show t ≤ finrank K T.val by rw [T.property]; omega)
    have h := preliminary R (hd.mono_left hR) hl 1 (by omega)
    have h' := scaled R T hd hl 0 (by omega)
    norm_num at h h'
    linarith only [h,h']

end StarSmall

open StarSmall

/-- Fewer than three quarters of a star can meet a fixed small space in a plane. -/
theorem star_small (P : Gr K V 1) (C : Gr K V k) (F : Finset (Gr K V l))
    (hk : 1 ≤ k) (hl : 1 ≤ l) (_hk' : k < finrank K V) (hl' : l < finrank K V)
    (hkl : k ≤ finrank K V - l + 1)
    (hp : ∀ A ∈ F, P.val ≤ A.val)
    (hc : ∀ A ∈ F, 2 ≤ finrank K (A.val ⊓ C.val : Submodule K V)) :
    ratio F < 3/4 := by
  obtain ⟨D,hd⟩ := exists_isCompl P.val
  have hd' := Submodule.finrank_add_eq_of_isCompl hd
  rw [P.property] at hd'
  have h := Submodule.finrank_sup_add_finrank_inf_eq C.val D
  rw [C.property] at h
  have := (C.val ⊔ D : Submodule K V).finrank_le
  obtain ⟨T,hT⟩ := Rigid.below (C.val ⊓ D)
    (show k-1 ≤ finrank K (C.val ⊓ D : Submodule K V) by omega)
  have hTC := hT.trans inf_le_left
  have hdis : Disjoint F (avoid l P T.val) := by
    rw [Finset.disjoint_left]
    intro A hA ha
    have hta := (mem_avoid.mp ha).1
    have h0 := Rigid.sup_dim (hta.mono_right (show A.val ⊓ C.val ≤ A.val from inf_le_left))
    have hle := Submodule.finrank_mono (sup_le hTC (show A.val ⊓ C.val ≤ C.val from inf_le_right))
    rw [h0,T.property,C.property] at hle
    have := hc A hA
    omega
  have hsub : F ∪ avoid l P T.val ⊆ star l P.val :=
    union_subset (fun A hA => (star_iff P A).mpr (hp A hA)) (avoid_subset _ _ _)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  have hcard' : (F.card : ℝ) + (avoid l P T.val).card ≤ (star l P.val).card := by
    exact_mod_cast hcard
  rw [ratio_card F hl'.le P, div_lt_iff₀ (star_pos P hl hl'.le)]
  have hq := quarter T (hd.disjoint.symm.mono_left (hT.trans inf_le_right)) hl (by omega)
  linarith only [hcard',hq]

end FT
