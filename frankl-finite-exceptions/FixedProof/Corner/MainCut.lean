module

public import FixedProof.Corner.MainTail
public import FixedProof.LargeT.Template

@[expose] public section

/-! Lemma 6 summed over the witnesses, and Lemma 7 (cut). -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ : ℝ} {P : Dat r}

theorem geo {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (n : ℕ) : ∑ v ∈ range n, Real.exp (-(α * v)) ≤ 2 / α := by
  have e : ∀ v : ℕ, Real.exp (-(α * v)) = Real.exp (-α) ^ v := fun v => by rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [e]
  have h2 : Real.exp (-α) ≤ 1 - α / 2 := by
    have h3 := Real.add_one_le_exp α
    have h4 : Real.exp (-α) ≤ (α + 1)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h3
    refine h4.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h5 := Real.exp_pos (-α)
  have h6 := geom_sum_mul_neg (Real.exp (-α)) n
  have h7 : 0 ≤ ∑ v ∈ range n, Real.exp (-α) ^ v := sum_nonneg fun _ _ => by positivity
  rw [le_div_iff₀ h0]
  have h8 := mul_le_mul_of_nonneg_left (show α / 2 ≤ 1 - Real.exp (-α) by linarith) h7
  have : 0 ≤ Real.exp (-α) ^ n := by positivity
  linarith

theorem count_le (w : ℝ) (hw : 1 ≤ w) (n : ℕ) : (((range n).filter fun v : ℕ => (v:ℝ) ≤ 2 * w).card : ℝ) ≤ 3 * w := by
  have h1 : (range n).filter (fun v : ℕ => (v:ℝ) ≤ 2 * w) ⊆ range (⌊2 * w⌋₊ + 1) := fun v hv =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hv).2))
  have h2 := card_le_card h1
  rw [card_range] at h2
  have h3 := Nat.floor_le (show 0 ≤ 2 * w by linarith)
  have : (((range n).filter fun v : ℕ => (v:ℝ) ≤ 2 * w).card : ℝ) ≤ (⌊2 * w⌋₊ : ℝ) + 1 := by exact_mod_cast h2
  linarith

/-- `Z = exp (- h² T² / (600 w))` -/
noncomputable def Zz (P : Dat r) (T : ℝ) : ℝ := Real.exp (-(P.h ^ 2 * T ^ 2 / (600 * P.w)))

theorem Nice.h2w (N : Nice δ P) : 1 / P.h ^ 2 ≤ P.w / 100 := by
  have := N.h0
  rw [div_le_iff₀ (by positivity)]
  have h1 := N.wh2
  have := mul_le_mul_of_nonneg_right N.d1 (show 0 ≤ P.w * P.h ^ 2 by have := N.w0; positivity)
  linarith

theorem sum_far (N : Nice δ P) {T : ℝ} (T0 : 0 < T) (Tw : T ≤ P.w / 4) :
    ∑ v ∈ (range (P.n + 1)).filter (fun v : ℕ => T / 8 < |(v:ℝ) - P.w|),
      Real.exp (-(P.h ^ 2 * (v - P.w) ^ 2 / (4 * max (v:ℝ) P.w))) ≤ P.w ^ 2 * Zz P T := by
  have hh := N.h0
  have w0 := N.w0
  have w100 := N.w100
  have h1 : P.h ≤ 1 := by linarith [N.hle, N.d1]
  have hp : ∀ v ∈ (range (P.n + 1)).filter (fun v : ℕ => T / 8 < |(v:ℝ) - P.w|),
      Real.exp (-(P.h ^ 2 * (v - P.w) ^ 2 / (4 * max (v:ℝ) P.w))) ≤
        Zz P T * ((if (v:ℝ) ≤ 2 * P.w then 1 else 0) + Real.exp (-(P.h ^ 2 / 32 * v))) := fun v hv => by
    have hv2 := (mem_filter.mp hv).2
    have hsq : (T / 8) ^ 2 ≤ (v - P.w) ^ 2 := by rw [← sq_abs (v - P.w)]; exact pow_le_pow_left₀ (by linarith) hv2.le 2
    unfold Zz
    split
    · rename_i h
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1 + Real.exp (-(P.h ^ 2 / 32 * v)) by linarith [Real.exp_pos (-(P.h ^ 2 / 32 * v))]) (Real.exp_pos _).le)
      rw [mul_one, Real.exp_le_exp, neg_le_neg_iff]
      have hm : max (v:ℝ) P.w ≤ 2 * P.w := max_le h (by linarith)
      have hm0 : 0 < max (v:ℝ) P.w := lt_of_lt_of_le w0 (le_max_right _ _)
      calc P.h ^ 2 * T ^ 2 / (600 * P.w) ≤ P.h ^ 2 * (T / 8) ^ 2 / (4 * (2 * P.w)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 0 ≤ P.h ^ 2 * T ^ 2 * P.w := by positivity
            linarith
        _ ≤ _ := by gcongr
    · rename_i h
      push Not at h
      rw [zero_add, ← Real.exp_add, Real.exp_le_exp, max_eq_left (by linarith)]
      have v0 : (0:ℝ) < v := by linarith
      have h2 : (v:ℝ) / 16 ≤ (v - P.w) ^ 2 / (4 * v) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (v / 2) ^ 2 ≤ (v - P.w) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ P.h ^ 2 by positivity)
      have h4 : P.h ^ 2 * T ^ 2 / (600 * P.w) ≤ P.h ^ 2 * (P.w / 16) := by
        rw [div_le_iff₀ (by positivity)]
        have : T ^ 2 ≤ (P.w / 4) ^ 2 := pow_le_pow_left₀ T0.le Tw 2
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ P.h ^ 2 by positivity)
        have : 0 ≤ P.h ^ 2 * P.w ^ 2 := by positivity
        linarith
      have h5 : P.h ^ 2 * (P.w / 16) ≤ P.h ^ 2 * (v / 32) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : P.h ^ 2 * (v - P.w) ^ 2 / (4 * v) = P.h ^ 2 * ((v - P.w) ^ 2 / (4 * v)) := by ring
      rw [e]; linarith
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => ?_).trans ?_
  · have := Real.exp_pos (-(P.h ^ 2 / 32 * v)); split <;> linarith
  rw [sum_add_distrib, sum_boole]
  have c1 := count_le P.w (by linarith) (P.n + 1)
  have c2 := geo (α := P.h ^ 2 / 32) (by positivity) (by nlinarith) (P.n + 1)
  have e : 2 / (P.h ^ 2 / 32) = 64 * (1 / P.h ^ 2) := by field_simp; norm_num
  rw [e] at c2
  have := N.h2w
  nlinarith

theorem sum_high (N : Nice δ P) {T : ℝ} (T0 : 0 < T) (Tw : T ≤ P.w / 4) :
    ∑ j ∈ (range (P.n + 1)).filter (fun j : ℕ => P.w + T ≤ j),
      ((j:ℝ) + 1) * Real.exp (-(P.h ^ 2 * (j - P.w) ^ 2 / (10 * j))) ≤ P.w ^ 3 * Zz P T := by
  have hh := N.h0
  have w0 := N.w0
  have w100 := N.w100
  have h1 : P.h ≤ 1 := by linarith [N.hle, N.d1]
  have hp : ∀ j ∈ (range (P.n + 1)).filter (fun j : ℕ => P.w + T ≤ j),
      ((j:ℝ) + 1) * Real.exp (-(P.h ^ 2 * (j - P.w) ^ 2 / (10 * j))) ≤
        Zz P T * ((if (j:ℝ) ≤ 2 * P.w then 3 * P.w else 0) + 100 / P.h ^ 2 * Real.exp (-(P.h ^ 2 / 100 * j))) := fun j hj => by
    have hj2 := (mem_filter.mp hj).2
    have j0 : (0:ℝ) < j := by linarith
    have hE : 0 < 100 / P.h ^ 2 * Real.exp (-(P.h ^ 2 / 100 * j)) := by positivity
    unfold Zz
    split
    · rename_i h
      have h2 : Real.exp (-(P.h ^ 2 * (j - P.w) ^ 2 / (10 * j))) ≤ Real.exp (-(P.h ^ 2 * T ^ 2 / (600 * P.w))) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        have : T ^ 2 ≤ (j - P.w) ^ 2 := pow_le_pow_left₀ T0.le (by linarith) 2
        calc P.h ^ 2 * T ^ 2 / (600 * P.w) ≤ P.h ^ 2 * T ^ 2 / (10 * (2 * P.w)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ ≤ _ := by gcongr
      calc _ ≤ (3 * P.w) * Real.exp (-(P.h ^ 2 * T ^ 2 / (600 * P.w))) :=
            mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by linarith)
        _ = Real.exp (-(P.h ^ 2 * T ^ 2 / (600 * P.w))) * (3 * P.w) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    · rename_i h
      push Not at h
      have h2 : (j:ℝ) / 40 ≤ (j - P.w) ^ 2 / (10 * j) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (j / 2) ^ 2 ≤ (j - P.w) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ P.h ^ 2 by positivity)
      have h4 : P.h ^ 2 * T ^ 2 / (600 * P.w) ≤ P.h ^ 2 * (P.w / 400) := by
        rw [div_le_iff₀ (by positivity)]
        have : T ^ 2 ≤ (P.w / 4) ^ 2 := pow_le_pow_left₀ T0.le Tw 2
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ P.h ^ 2 by positivity)
        have : 0 ≤ P.h ^ 2 * P.w ^ 2 := by positivity
        linarith
      have h5 : P.h ^ 2 * (P.w / 400) ≤ P.h ^ 2 * (j / 800) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h6 : (j:ℝ) + 1 ≤ 100 / P.h ^ 2 * Real.exp (P.h ^ 2 / 100 * j) := by
        have h7 := Real.add_one_le_exp (P.h ^ 2 / 100 * j)
        have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 100 / P.h ^ 2 by positivity)
        have e : 100 / P.h ^ 2 * (P.h ^ 2 / 100 * j + 1) = j + 100 / P.h ^ 2 := by field_simp
        rw [e] at h8
        have : 1 ≤ 100 / P.h ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      rw [zero_add]
      calc _ ≤ 100 / P.h ^ 2 * Real.exp (P.h ^ 2 / 100 * j) * Real.exp (-(P.h ^ 2 * (j - P.w) ^ 2 / (10 * j))) :=
            mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
        _ = 100 / P.h ^ 2 * Real.exp (P.h ^ 2 / 100 * j + -(P.h ^ 2 * (j - P.w) ^ 2 / (10 * j))) := by rw [Real.exp_add]; ring
        _ ≤ 100 / P.h ^ 2 * Real.exp (-(P.h ^ 2 * T ^ 2 / (600 * P.w)) + -(P.h ^ 2 / 100 * j)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have e : P.h ^ 2 * (j - P.w) ^ 2 / (10 * j) = P.h ^ 2 * ((j - P.w) ^ 2 / (10 * j)) := by ring
            have : 0 ≤ P.h ^ 2 * j := by positivity
            rw [e]; linarith
        _ = _ := by rw [Real.exp_add]; ring
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => ?_).trans ?_
  · have : 0 < 100 / P.h ^ 2 * Real.exp (-(P.h ^ 2 / 100 * j)) := by positivity
    split <;> linarith
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  have c1 := count_le P.w (by linarith) (P.n + 1)
  have c2 := geo (α := P.h ^ 2 / 100) (by positivity) (by nlinarith) (P.n + 1)
  have e : 2 / (P.h ^ 2 / 100) = 200 * (1 / P.h ^ 2) := by field_simp; norm_num
  rw [e] at c2
  have h2 := N.h2w
  have h20 : 0 < 1 / P.h ^ 2 := by positivity
  have e2 : 100 / P.h ^ 2 = 100 * (1 / P.h ^ 2) := by ring
  rw [e2]
  have c3 := mul_le_mul_of_nonneg_right c1 (show 0 ≤ 3 * P.w by linarith)
  have c4 : 100 * (1 / P.h ^ 2) * ∑ j ∈ range (P.n + 1), Real.exp (-(P.h ^ 2 / 100 * j)) ≤ P.w * (2 * P.w) := by
    refine mul_le_mul (by linarith) (by linarith) (sum_nonneg fun _ _ => (Real.exp_pos _).le) w0.le
  have c5 : 100 * P.w ^ 2 ≤ P.w ^ 3 := by
    have : P.w ^ 3 = P.w * P.w ^ 2 := by ring
    rw [this]; gcongr
  nlinarith

/-- a row `A` is bad: a late own witness, or many labels below `m` -/
def Bad (P : Dat r) (T : ℝ) (m : ℕ) (A : Finset ℕ) : Prop :=
  (∃ j ≤ P.n, P.w + T ≤ (j:ℝ) ∧ r * sz j A + P.t ≤ j) ∨ P.x m + 4 * (P.h * T) ≤ sz m A

theorem bad_total (N : Nice δ P) {C : ℝ} (hC : 1 ≤ C) (hR : RB C P) {T : ℝ} (T0 : 0 < T) (Tw : T ≤ P.w / 4) {m : ℕ} (hm : m ≤ P.n)
    (hmT : P.w + T ≤ m) (hmT' : (m:ℝ) ≤ P.w + 2 * T) {D : Fin r → Finset (Finset ℕ)} (hD : ∀ i, D i ⊆ Cn P.n P.d) (i₀ : Fin r)
    {Q : Finset (Fin r → Finset ℕ)} (hQ : ∀ A ∈ Q, (∀ i, A i ∈ D i) ∧ (∃ v ≤ P.n, ∑ i, sz v (A i) + P.t ≤ v) ∧ Bad P T m (A i₀)) :
    (Q.card : ℝ) ≤ P.un ^ r * ((4 * C / P.h) ^ r * (P.w ^ 5 * Zz P T)) := by
  have w0 := N.w0
  have w100 := N.w100
  have hh := N.h0
  have hu := P.un_pos
  have hC0 : 0 < C := by linarith
  have Z0 : 0 < Zz P T := Real.exp_pos _
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = P.un ^ r * (4 * C / P.h) ^ r := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  let F1 : ℕ → Finset (Fin r → Finset ℕ) := fun v => Q.filter fun A => ∑ i, sz v (A i) + P.t ≤ v
  let F2 : ℕ → ℕ → Finset (Fin r → Finset ℕ) := fun v j => (F1 v).filter fun A => r * sz j (A i₀) + P.t ≤ j
  let F3 : ℕ → Finset (Fin r → Finset ℕ) := fun v => (F1 v).filter fun A => P.x m + 4 * (P.h * T) ≤ sz m (A i₀)
  have hF1 : ∀ v, WQ P v (F1 v) := fun v =>
    ⟨fun A hA i => hD i ((hQ A (mem_filter.mp hA).1).1 i), fun A hA => (mem_filter.mp hA).2⟩
  have hF2 : ∀ v j, WQ P v (F2 v j) := fun v j =>
    ⟨fun A hA i => (hF1 v).1 A (mem_filter.mp hA).1 i, fun A hA => (hF1 v).2 A (mem_filter.mp hA).1⟩
  have hF3 : ∀ v, WQ P v (F3 v) := fun v =>
    ⟨fun A hA i => (hF1 v).1 A (mem_filter.mp hA).1 i, fun A hA => (hF1 v).2 A (mem_filter.mp hA).1⟩
  let I1 := (range (P.n + 1)).filter fun v : ℕ => T / 8 < |(v:ℝ) - P.w|
  let I2 := (range (P.n + 1)).filter fun v : ℕ => ¬ T / 8 < |(v:ℝ) - P.w|
  let J := (range (P.n + 1)).filter fun j : ℕ => P.w + T ≤ j
  have hsub : Q ⊆ (I1.biUnion F1 ∪ I2.biUnion fun v => J.biUnion (F2 v)) ∪ I2.biUnion F3 := fun A hA => by
    obtain ⟨-, ⟨v, hv, h1⟩, h2⟩ := hQ A hA
    have hvr : v ∈ range (P.n + 1) := mem_range.mpr (by omega)
    have hA1 : A ∈ F1 v := mem_filter.mpr ⟨hA, h1⟩
    by_cases hf : T / 8 < |(v:ℝ) - P.w|
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hvr, hf⟩, hA1⟩))
    · have hvI : v ∈ I2 := mem_filter.mpr ⟨hvr, hf⟩
      rcases h2 with ⟨j, hj, h3, h4⟩ | h3
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨v, hvI, mem_biUnion.mpr
          ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), h3⟩, mem_filter.mpr ⟨hA1, h4⟩⟩⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨v, hvI, mem_filter.mpr ⟨hA1, h3⟩⟩)
  have near : ∀ v ∈ I2, v ≤ P.n ∧ P.w - T / 8 ≤ v ∧ (v:ℝ) ≤ P.w + T / 8 := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    obtain ⟨h3, h4⟩ := abs_le.mp (not_lt.mp h2)
    exact ⟨by have := mem_range.mp h1; omega, by linarith, by linarith⟩
  have cI2 : (I2.card : ℝ) ≤ 3 * P.w := by
    refine le_trans (Nat.cast_le.mpr (card_le_card fun v hv => ?_)) (count_le P.w (by linarith) (P.n + 1))
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, by linarith [(near v hv).2.2]⟩
  have b1 : ((I1.biUnion F1).card : ℝ) ≤ G * (P.w ^ 2 * Zz P T) := by
    have h1 : ((I1.biUnion F1).card : ℝ) ≤ ∑ v ∈ I1, ((F1 v).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine h1.trans ((sum_le_sum fun v hv => ?_).trans ((mul_sum I1 _ G).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_far N T0 Tw) G0.le)))
    rw [hG, mul_assoc]
    exact tail_far N hC hR (by have := mem_range.mp (mem_filter.mp hv).1; omega) (hF1 v)
  have b2 : ((I2.biUnion fun v => J.biUnion (F2 v)).card : ℝ) ≤ 3 * P.w * (G * (P.w ^ 3 * Zz P T)) := by
    have h1 : ((I2.biUnion fun v => J.biUnion (F2 v)).card : ℝ) ≤ ∑ v ∈ I2, ((J.biUnion (F2 v)).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h1.trans ((sum_le_card_nsmul _ _ (G * (P.w ^ 3 * Zz P T)) fun v hv => ?_).trans ?_)
    · have h2 : ((J.biUnion (F2 v)).card : ℝ) ≤ ∑ j ∈ J, ((F2 v j).card : ℝ) := by exact_mod_cast card_biUnion_le
      refine h2.trans ((sum_le_sum fun j hj => ?_).trans ((mul_sum J _ G).symm.trans_le
        (mul_le_mul_of_nonneg_left (sum_high N T0 Tw) G0.le)))
      rw [hG, mul_assoc]
      obtain ⟨h3, h4⟩ := mem_filter.mp hj
      exact tail_high N hC hR (near v hv).1 (by have := mem_range.mp h3; omega) i₀ (hF2 v j) T0 (near v hv).2.2 h4
        fun A hA => (mem_filter.mp hA).2
    · rw [nsmul_eq_mul]; gcongr
  have b3 : ((I2.biUnion F3).card : ℝ) ≤ 3 * P.w * (G * (8 * Zz P T)) := by
    have h1 : ((I2.biUnion F3).card : ℝ) ≤ ∑ v ∈ I2, ((F3 v).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine h1.trans ((sum_le_card_nsmul _ _ (G * (8 * Zz P T)) fun v hv => ?_).trans ?_)
    · rw [hG, mul_assoc]
      refine (tail_size N hC hR hm i₀ (hF3 v) T0 Tw (near v hv).2.1 (near v hv).2.2 hmT hmT' fun A hA => (mem_filter.mp hA).2).trans ?_
      have : Real.exp (-(P.h ^ 2 * T ^ 2 / (10 * P.w))) ≤ Zz P T := by
        unfold Zz
        rw [Real.exp_le_exp, neg_le_neg_iff]
        gcongr; linarith
      gcongr
    · rw [nsmul_eq_mul]; gcongr
  have h1 : (Q.card : ℝ) ≤ (I1.biUnion F1).card + (I2.biUnion fun v => J.biUnion (F2 v)).card + (I2.biUnion F3).card := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [← mul_assoc, ← hG]
  have h2 : P.w ^ 2 + 3 * P.w * P.w ^ 3 + 3 * P.w * 8 ≤ P.w ^ 5 := by
    have e5 : P.w ^ 5 = P.w * P.w ^ 4 := by ring
    have e4 : P.w ^ 4 = P.w ^ 2 * P.w ^ 2 := by ring
    have k1 : 1 ≤ P.w ^ 2 := by nlinarith
    have k2 : P.w ≤ P.w ^ 2 := by nlinarith
    have k3 : P.w ^ 2 ≤ P.w ^ 4 := by rw [e4]; exact le_mul_of_one_le_left (by linarith) k1
    have k4 : 100 * P.w ^ 4 ≤ P.w ^ 5 := by rw [e5]; gcongr
    have e : 3 * P.w * P.w ^ 3 = 3 * P.w ^ 4 := by ring
    rw [e]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos G0 Z0).le
  linarith

end Corner
