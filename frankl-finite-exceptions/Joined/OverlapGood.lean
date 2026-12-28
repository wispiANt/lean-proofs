module

public import Joined.Independent
public import Joined.OverlapMass

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

private def jointFieldWeight {n : ℕ} (a b : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i, jointBitWeight a b 0 (x i) (y i)

private theorem jointFieldWeight_nonneg {n : ℕ} (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a+b ≤ 1) (x y : Fin n → Bool) :
    0 ≤ jointFieldWeight a b x y := by
  apply prod_nonneg
  intro i _
  cases x i <;> cases y i <;> simp [jointBitWeight] <;> linarith

private theorem first_field_marginal {n : ℕ} (a b : ℝ) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, jointFieldWeight a b x y) = indicatorWeight (fun _ => a) x := by
  unfold jointFieldWeight indicatorWeight
  rw [← Fintype.prod_sum (fun i (z : Bool) => jointBitWeight a b 0 (x i) z)]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> simp [Fintype.sum_bool,jointBitWeight] <;> ring

private theorem jointFieldWeight_swap {n : ℕ} (a b : ℝ) (x y : Fin n → Bool) :
    jointFieldWeight a b x y = jointFieldWeight b a y x := by
  unfold jointFieldWeight
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp [jointBitWeight] <;> ring

private theorem indicatorWeight_total {n : ℕ} (p : Fin n → ℝ) :
    (∑ x : Fin n → Bool, indicatorWeight p x) = 1 := by
  unfold indicatorWeight
  rw [← Fintype.prod_sum (f := fun i (b : Bool) => if b then p i else 1-p i)]
  simp

private theorem bit_thinning_count_bad {n : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {A : ℕ} (hA : 1000 ≤ A) (hμ₁ : (A : ℝ) + (A : ℝ)/10 ≤ n*a + 1)
    (hμ₂ : n*a ≤ (11/10 : ℝ)*A) :
    indicatorProb (fun _ : Fin n => a)
      (fun v => ¬ ((A : ℝ) ≤ 1+v ∧ 1+v ≤ 2*(A : ℝ))) ≤ 1/4 := by
  classical
  have hAR : (1000 : ℝ) ≤ A := by exact_mod_cast hA
  let ε : ℝ := (A : ℝ)/10
  have hε : 0 < ε := by unfold ε; linarith
  have hμ : 0 ≤ (n : ℝ)*a := mul_nonneg (by positivity) ha.1
  have hchern := independent_indicator_chernoff (n := n) (p := fun _ => a) (fun _ => ha) hε.le
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hchern
  have hbound (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 2/3) :
      Real.exp (-(ε^2 / (2 * ((n : ℝ)*a) + c*ε))) ≤ 1/8 := by
    by_cases hden : 2 * ((n : ℝ)*a) + c*ε = 0
    · have hpos : 0 < (n : ℝ)*a := by
        linarith
      have hmul := mul_nonneg hc0 hε.le
      linarith
    have hpos : 0 < 2 * ((n : ℝ)*a) + c*ε :=
      lt_of_le_of_ne (by nlinarith only [hμ, mul_nonneg hc0 hε.le]) (Ne.symm hden)
    have hratio : 4 ≤ ε^2 / (2 * ((n : ℝ)*a) + c*ε) := by
      rw [le_div_iff₀ hpos]
      have hupper := mul_le_mul_of_nonneg_right hc1 hε.le
      unfold ε at *
      nlinarith only [hAR,hμ₂,hupper,
        mul_nonneg (sub_nonneg.mpr hAR) (show 0 ≤ (A : ℝ) by positivity)]
    refine (Real.exp_le_exp.mpr (neg_le_neg hratio)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : 0 < (1/8 : ℝ))]
    have h := Real.add_one_le_exp (2 : ℝ)
    rw [show (4 : ℝ) = 2+2 by norm_num, Real.exp_add]
    norm_num
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos 2).le]
  have htop : indicatorProb (fun _ : Fin n => a) (fun v => (n : ℝ)*a+ε ≤ v) ≤ 1/8 := by
    refine hchern.1.trans ?_
    convert hbound (2/3) (by norm_num) le_rfl using 1 <;> ring
  have hbottom : indicatorProb (fun _ : Fin n => a) (fun v => v ≤ (n : ℝ)*a-ε) ≤ 1/8 := by
    refine hchern.2.trans ?_
    simpa using hbound 0 le_rfl (by norm_num)
  refine le_trans ?_ (show (1/8 : ℝ) + 1/8 ≤ 1/4 by norm_num)
  refine le_trans ?_ (add_le_add hbottom htop)
  unfold indicatorProb
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hw : 0 ≤ indicatorWeight (fun _ : Fin n => a) x := by
    exact prod_nonneg fun i _ => by split_ifs <;> linarith [ha.1,ha.2]
  by_cases hx : ((A : ℝ) ≤ 1+indicatorCount x ∧ 1+indicatorCount x ≤ 2*(A : ℝ))
  · rw [ite_eq_right (not_not.mpr hx)]
    split_ifs <;> linarith
  · by_cases hlow : (A : ℝ) ≤ 1+indicatorCount x
    · have htop' : (n : ℝ)*a+ε ≤ indicatorCount x := by
        have hhi : ¬ 1+indicatorCount x ≤ 2*(A : ℝ) := fun h => hx ⟨hlow,h⟩
        unfold ε
        linarith
      simp only [hx,not_false_eq_true,ite_true,ite_eq_left htop']
      split_ifs <;> linarith
    · have hbottom' : indicatorCount x ≤ (n : ℝ)*a-ε := by
        unfold ε
        linarith
      simp only [hx,not_false_eq_true,ite_true,ite_eq_left hbottom']
      split_ifs <;> linarith

private def thinningCountRange {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Prop :=
  (k : ℝ) ≤ 1+indicatorCount x ∧ 1+indicatorCount x ≤ 2*(k : ℝ)

open Classical in
private theorem joint_good_fields {n k l : ℕ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (hA : indicatorProb (fun _ : Fin n => a)
      (fun v => ¬ ((k : ℝ) ≤ 1+v ∧ 1+v ≤ 2*(k : ℝ))) ≤ 1/4)
    (hB : indicatorProb (fun _ : Fin n => b)
      (fun v => ¬ ((l : ℝ) ≤ 1+v ∧ 1+v ≤ 2*(l : ℝ))) ≤ 1/4) :
    1/2 ≤ ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      if thinningCountRange k x ∧ thinningCountRange l y then jointFieldWeight a b x y else 0 := by
  classical
  let G := ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if thinningCountRange k x ∧ thinningCountRange l y then jointFieldWeight a b x y else 0
  let A := ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if ¬ thinningCountRange k x then jointFieldWeight a b x y else 0
  let B := ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    if ¬ thinningCountRange l y then jointFieldWeight a b x y else 0
  have hX : A ≤ 1/4 := by
    unfold A
    convert hA using 1
    unfold indicatorProb
    refine sum_congr rfl fun x _ => ?_
    by_cases h : (k : ℝ) ≤ 1+indicatorCount x ∧ 1+indicatorCount x ≤ 2*(k : ℝ)
    · have h' : thinningCountRange k x := h
      simp [h,h']
    · have h' : ¬ thinningCountRange k x := h
      simp [h,h',first_field_marginal]
  have hY : B ≤ 1/4 := by
    unfold B
    rw [sum_comm]
    convert hB using 1
    unfold indicatorProb
    refine sum_congr rfl fun y _ => ?_
    by_cases h : (l : ℝ) ≤ 1+indicatorCount y ∧ 1+indicatorCount y ≤ 2*(l : ℝ)
    · have h' : thinningCountRange l y := h
      simp [h,h']
    · have h' : ¬ thinningCountRange l y := h
      simp [h,h',jointFieldWeight_swap a b,first_field_marginal]
  have htotal : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, jointFieldWeight a b x y) = 1 := by
    simp only [first_field_marginal, indicatorWeight_total]
  have hcover : 1 ≤ G+A+B := by
    rw [← htotal]
    unfold G A B
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have hW := jointFieldWeight_nonneg a b ha hb hab x y
    by_cases hx : thinningCountRange k x <;> by_cases hy : thinningCountRange l y <;>
      simp [hx,hy] <;> linarith
  change 1/2 ≤ G
  linarith only [hcover,hX,hY]

private theorem bit_count_eq_card {n : ℕ} (x : Fin n → Bool) :
    indicatorCount x = (bitFieldSupport x).card := by
  simp [indicatorCount, bitFieldSupport, sum_boole]

private theorem bit_support_cons_count {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    ((bitFieldSupport (Fin.cons b x)).card : ℝ) = (if b then 1 else 0)+indicatorCount x := by
  rw [← bit_count_eq_card]
  simp only [indicatorCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sum_bits_cons {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ x, f x) = ∑ b : Bool, ∑ x : Fin n → Bool, f (Fin.cons b x) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Bool).sum_comp f, Fintype.sum_prod_type]
  rfl

open Classical in
private theorem markedGood_zero_cons {n k l : ℕ} (a b : ℝ) (bx by' : Bool) (x y : Fin n → Bool) :
    markedGoodWeight a b k l (0 : Fin (n+1)) (Fin.cons bx x) (Fin.cons by' y) =
      if bx = true ∧ by' = true ∧ thinningCountRange k x ∧ thinningCountRange l y then
        jointFieldWeight a b x y else 0 := by
  classical
  have hprod : (∏ j ∈ (univ : Finset (Fin (n+1))).erase 0,
      jointBitWeight a b 0 ((Fin.cons bx x : Fin (n+1) → Bool) j) ((Fin.cons by' y : Fin (n+1) → Bool) j)) = jointFieldWeight a b x y := by
    let F (j : Fin (n+1)) := if j = 0 then 1 else
      jointBitWeight a b 0 ((Fin.cons bx x : Fin (n+1) → Bool) j) ((Fin.cons by' y : Fin (n+1) → Bool) j)
    calc
      _ = ∏ j ∈ (univ : Finset (Fin (n+1))).erase 0, F j := by
        refine prod_congr rfl fun j hj => ?_
        simp [F, (mem_erase.mp hj).1]
      _ = ∏ j, F j := Finset.prod_erase _ (by simp [F])
      _ = _ := by
        rw [Fin.prod_univ_succ]
        simp [F,jointFieldWeight]
  unfold markedGoodWeight
  rw [hprod]
  by_cases hxy : ∃ i, x i = true ∧ y i = true
  · obtain ⟨i,hx,hy⟩ := hxy
    have hz : jointFieldWeight a b x y = 0 := prod_eq_zero (mem_univ i) (by simp [hx,hy,jointBitWeight])
    simp [hz]
  · have hnot (i : Fin n) : ¬ (x i = true ∧ y i = true) := fun h => hxy ⟨i,h⟩
    have hsupport : bitFieldSupport (Fin.cons bx x) ∩ bitFieldSupport (Fin.cons by' y) = {0} ↔
        bx = true ∧ by' = true := by
      constructor
      · intro h
        have hx : (0 : Fin (n+1)) ∈ bitFieldSupport (Fin.cons bx x) ∩ bitFieldSupport (Fin.cons by' y) := by
          simp [h]
        simpa [bitFieldSupport] using hx
      · intro h
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [bitFieldSupport,h.1,h.2]
        · simp [bitFieldSupport,hnot i]
    simp only [goodThinningField, hsupport, thinningCountRange]
    by_cases hx : bx = true <;> by_cases hy : by' = true
    · subst bx
      subst by'
      have hk₁ : ((bitFieldSupport (Fin.cons true x)).card : ℝ) = 1+indicatorCount x := by
        simpa using bit_support_cons_count true x
      have hl₁ : ((bitFieldSupport (Fin.cons true y)).card : ℝ) = 1+indicatorCount y := by
        simpa using bit_support_cons_count true y
      have he :
          (k ≤ (bitFieldSupport (Fin.cons true x)).card ∧
            (bitFieldSupport (Fin.cons true x)).card ≤ k+k ∧
            l ≤ (bitFieldSupport (Fin.cons true y)).card ∧
            (bitFieldSupport (Fin.cons true y)).card ≤ l+l) ↔
          (((k : ℝ) ≤ 1+indicatorCount x ∧ 1+indicatorCount x ≤ 2*(k : ℝ)) ∧
            (l : ℝ) ≤ 1+indicatorCount y ∧ 1+indicatorCount y ≤ 2*(l : ℝ)) := by
        rw [← hk₁, ← hl₁, two_mul, two_mul]
        norm_cast
        tauto
      simp [he]
    all_goals simp [hx,hy]

private theorem markedGoodWeight_map {m k l : ℕ} (a b : ℝ)
    (e : Equiv.Perm (Fin m)) (i : Fin m) (x y : Fin m → Bool) :
    markedGoodWeight a b k l (e i) (bitPerm e x) (bitPerm e y) =
      markedGoodWeight a b k l i x y := by
  classical
  have hgood : goodThinningField k l (e i) (bitPerm e x) (bitPerm e y) ↔
      goodThinningField k l i x y := by
    unfold goodThinningField
    have he : (bitFieldSupport x ∩ bitFieldSupport y).map e.toEmbedding = {e i} ↔
        bitFieldSupport x ∩ bitFieldSupport y = {i} := by
      change _ = ({i} : Finset (Fin m)).map e.toEmbedding ↔ _
      exact map_inj
    simp only [support_bitPerm, ← map_inter, he, Finset.card_map]
  have hprod : (∏ j ∈ (univ : Finset (Fin m)).erase (e i),
      jointBitWeight a b 0 (bitPerm e x j) (bitPerm e y j)) =
      (∏ j ∈ (univ : Finset (Fin m)).erase i, jointBitWeight a b 0 (x j) (y j)) := by
    symm
    refine Finset.prod_equiv e (fun j => ?_) (fun j _ => ?_)
    · simp
    · simp
  unfold markedGoodWeight
  by_cases h : goodThinningField k l i x y
  · rw [ite_eq_left (hgood.mpr h), ite_eq_left h,hprod]
  · rw [ite_eq_right (fun hh => h (hgood.mp hh)), ite_eq_right h]

/-- The good marked event has sufficient mass for the thinning coefficient.
The rank hypotheses are a fixed absolute threshold. -/
theorem bit_thinning_good_mass {n k l : ℕ} (hk : 1000 ≤ k) (hl : 1000 ≤ l)
    (a b : ℝ) (ha : (n+1 : ℝ)*a = (11/10)*(k : ℝ))
    (hb : (n+1 : ℝ)*b = (11/10)*(l : ℝ)) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a+b ≤ 1)
    (i : Fin (n+1)) :
    1/2 ≤ ∑ x : Fin (n+1) → Bool, ∑ y : Fin (n+1) → Bool, markedGoodWeight a b k l i x y := by
  classical
  have hA := bit_thinning_count_bad (n := n) (a := a) (A := k)
    ⟨ha0,by linarith⟩ hk (by nlinarith) (by nlinarith)
  have hB := bit_thinning_count_bad (n := n) (a := b) (A := l)
    ⟨hb0,by linarith⟩ hl (by nlinarith) (by nlinarith)
  let e := Equiv.swap (0 : Fin (n+1)) i
  have hi : e 0 = i := Equiv.swap_apply_left _ _
  calc
    _ ≤ ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        if thinningCountRange k x ∧ thinningCountRange l y then jointFieldWeight a b x y else 0 :=
      joint_good_fields a b ha0 hb0 hab hA hB
    _ = ∑ x : Fin (n+1) → Bool, ∑ y : Fin (n+1) → Bool,
        markedGoodWeight a b k l 0 x y := by
      rw [sum_bits_cons]
      simp_rw [sum_bits_cons, markedGood_zero_cons]
      simp [Fintype.sum_bool]
    _ = _ := by
      rw [← hi, ← Equiv.sum_comp (bitPerm e) (fun x => ∑ y, markedGoodWeight a b k l (e 0) x y)]
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (bitPerm e) (fun y => markedGoodWeight a b k l (e 0) (bitPerm e x) y)]
      exact sum_congr rfl fun y _ => (markedGoodWeight_map a b e 0 x y).symm

/-- The absolute quantitative lower bound on the coefficient from §2.9,
for the specified dense Bernoulli marginals. -/
theorem bit_thinning_dense_coefficient_lower {n k l : ℕ} (hk : 1000 ≤ k) (hl : 1000 ≤ l)
    (a b : ℝ) (ha : (n+1 : ℝ)*a = (11/10)*(k : ℝ))
    (hb : (n+1 : ℝ)*b = (11/10)*(l : ℝ)) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a+b ≤ 1) :
    ((n+1 : ℕ) : ℝ) / 8 ≤ ∑ z ∈ overlapOrbit (n+1) k l 1, bitThinningSlope a b k l z :=
  bit_thinning_one_overlap_coefficient_lower a b ha0 hb0 hab
    (bit_thinning_good_mass hk hl a b ha hb ha0 hb0 hab)

end WindowSlices
