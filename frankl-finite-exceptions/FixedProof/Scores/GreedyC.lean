module

public import FixedProof.Scores.GreedyB

@[expose] public section

/-!
# The mean inequality for equal rows
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop}
variable {a : ℕ} {τ R : ℤ} {p₁ : ℝ}

/-- the greatest accepted total offset of a prefix of `c + 1` rows -/
noncomputable def Jm (f : ℤ → Finset α → Finset α → Prop) (κ e B : ℤ) (c : ℕ) (w : Od U) (w' : Od V) : ℤ :=
  cut (fun z => Pre f κ e c z w w') (-((c + 1) * B)) ((c + 1) * B)

theorem Jm_abs (hB : 0 ≤ B) (c : ℕ) (w : Od U) (w' : Od V) : |Jm f κ e B c w w'| ≤ (c + 1) * B := by
  have : 0 ≤ ((c : ℤ) + 1) * B := by positivity
  exact abs_le.2 ⟨cut_ge _ _ _, cut_le _ (by linarith)⟩

theorem card_Ioc_real {A A' : ℤ} (h : A ≤ A') : ((Ioc A A').card : ℝ) = A' - A := by
  have : ((Ioc A A').card : ℤ) = A' - A := by rw [Int.card_Ioc]; omega
  exact_mod_cast this

/-- the error for one more row -/
noncomputable def gerr (a : ℕ) (M : ℕ) (p₁ θ ε : ℝ) (τ B : ℤ) : ℝ :=
  1 / (p₁ ^ 4 * M) * ((a + 1) * (16 * (4 * (a + 1) ^ 2 * θ + 2 * |(τ : ℝ)| + 2)) + 2 * (a + 1) * B * √ε) * (16 * θ)

set_option maxHeartbeats 1000000 in
theorem next_mean (h : Nest V B L f) (hr : Room a U.card V.card B L κ e τ p₁ R) (hU : 0 < U.card) {θ ε : ℝ} (hθ : 1 ≤ θ)
    (hE : ∀ l, -B < l → l ≤ L → err U V f κ e l ≤ rh θ l ^ 2) (hE' : ∀ l ≤ 0, err U V f κ e l ≤ rh θ l ^ 2) (hε : 0 ≤ ε)
    (hT : ∀ c c' : ℕ, c + c' = a → ∀ z : ℤ, |z| ≤ (c + 1) * B → E2 U V (fun w w' => ii (Pre f κ e c z w w' ∧ Suf f κ e c' (τ + 1 - z) w w')) ≤ ε)
    {c : ℕ} (hc : c + 1 ≤ a) :
    E2 U V (fun w w' => (Jm f κ e B c w w' : ℝ)) + mT U V f κ e B L - gerr a U.card p₁ θ ε τ B ≤
      E2 U V fun w w' => (Jm f κ e B (c + 1) w w' : ℝ) := by
  have hB := hr.hB
  have hLB := hr.hLB
  have hL := hr.hL
  have hBr : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set A : ℤ := (c + 1) * B with hA
  have hA0 : 0 ≤ A := by positivity
  have hAa : A ≤ (a + 1) * B := (hr.ints c (by omega)).2.2.2.2.2.2.1
  let Tr : ℤ → Od U → Od V → ℤ := fun z w w' => cut (fun l => Row f κ e c z l w w') (-B) L
  have Tr_abs : ∀ z w w', |Tr z w w'| ≤ B := fun z w w' => abs_le.2 ⟨cut_ge _ _ _, (cut_le _ (by linarith)).trans hLB⟩
  -- the recursion
  have hrec : ∀ w w', Jm f κ e B c w w' + Tr (Jm f κ e B c w w') w w' ≤ Jm f κ e B (c + 1) w w' := by
    intro w w'
    set J := Jm f κ e B c w w' with hJ
    have hJa : |J| ≤ A := Jm_abs hB c w w'
    have h1 : Pre f κ e c J w w' := cut_self (pre_step h hr (by omega) w w') (by linarith) (pre_bot h hr (by omega) w w')
    have h2 : Row f κ e c J (Tr J w w') w w' := cut_self (row_step h hr hc (hJa.trans hAa) w w') (by linarith) (h.bot _ _ _ le_rfl)
    have h3 := join h hr hc w w' hJa (Tr_abs J w w') h1 h2
    obtain ⟨j1, j2⟩ := abs_le.1 hJa
    obtain ⟨t1, t2⟩ := abs_le.1 (Tr_abs J w w')
    have hA' : (((c + 1 : ℕ) : ℤ) + 1) * B = A + B := by push_cast; ring
    by_cases hlow : J + Tr J w w' ≤ -((((c + 1 : ℕ) : ℤ) + 1) * B)
    · exact hlow.trans (cut_ge _ _ _)
    · push Not at hlow
      exact (le_cut (pre_step h hr hc w w') hlow (by rw [hA']; linarith)).2 h3
  -- the change of the start
  have hz : ∀ z ∈ Ioc (-A) A, |z| ≤ A ∧ |z - 1| ≤ A := by
    intro z hz
    have := mem_Ioc.1 hz
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hl : ∀ l ∈ Ioc (-B) L, |l| ≤ B := by
    intro l hl
    have := mem_Ioc.1 hl
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have expand : ∀ w w', (Tr (Jm f κ e B c w w') w w' : ℝ) = Tr 0 w w' + ∑ z ∈ Ioc (-A) A, ∑ l ∈ Ioc (-B) L,
      (ii (Pre f κ e c z w w') - st z) * (ii (Row f κ e c z l w w') - ii (Row f κ e c (z - 1) l w w')) := by
    intro w w'
    have hJa : |Jm f κ e B c w w'| ≤ A := Jm_abs hB c w w'
    obtain ⟨j1, j2⟩ := abs_le.1 hJa
    have := telesc hA0 hA0 j1 j2 fun z => (Tr z w w' : ℝ)
    rw [sub_eq_iff_eq_add'] at this
    rw [this]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    have hz' := mem_Ioc.1 hz
    have e1 : (if z ≤ Jm f κ e B c w w' then (1 : ℝ) else 0) = ii (Pre f κ e c z w w') := by
      unfold ii; exact if_congr (le_cut (pre_step h hr (by omega) w w') hz'.1 hz'.2) rfl rfl
    rw [e1, ← mul_sum, sum_sub_distrib]
    simp only [Tr, cut_cast]; ring
  have mean0 : E2 U V (fun w w' => (Tr 0 w w' : ℝ)) = mT U V f κ e B L := by
    rw [mT_eq]
    simp only [Tr, cut_cast]
    rw [E2_add, E2_const, E2_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun l hl' => row_mean hr hc (by rw [abs_zero]; positivity) (hl l hl')
  have hC : 0 ≤ 1 / (p₁ ^ 4 * (U.card : ℝ)) := by have := hr.hp; positivity
  have bound : |∑ z ∈ Ioc (-A) A, ∑ l ∈ Ioc (-B) L, E2 U V (fun w w' =>
      (ii (Pre f κ e c z w w') - st z) * (ii (Row f κ e c z l w w') - ii (Row f κ e c (z - 1) l w w')))| ≤ gerr a U.card p₁ θ ε τ B := by
    set θ' := 4 * (a + 1) ^ 2 * θ + 2 * |(τ : ℝ)| + 2 with hθ'
    have hθ'1 : 1 ≤ θ' := by have := abs_nonneg (τ : ℝ); have : 0 ≤ 4 * ((a : ℝ) + 1) ^ 2 * θ := by positivity
                             linarith
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ z ∈ Ioc (-A) A, ∑ l ∈ Ioc (-B) L, 1 / (p₁ ^ 4 * (U.card : ℝ)) * (((a + 1) * rh θ' z + √ε) * rh θ l) := by
          refine sum_le_sum fun z hz' => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl' => ?_)
          refine (start_change hr hU hc ((hz z hz').1.trans hAa) (hl l hl')).trans (mul_le_mul_of_nonneg_left ?_ hC)
          refine mul_le_mul (pre_tail hr hθ hE' hε hT (by omega) (hz z hz').1) ?_ (Real.sqrt_nonneg _) ?_
          · have := mem_Ioc.1 hl'
            exact Real.sqrt_le_iff.2 ⟨rh_nonneg _ _, hE l this.1 this.2⟩
          · have := rh_nonneg θ' z; positivity
      _ = 1 / (p₁ ^ 4 * (U.card : ℝ)) * ((a + 1) * ∑ z ∈ Ioc (-A) A, rh θ' z + ((Ioc (-A) A).card : ℝ) * √ε) * ∑ l ∈ Ioc (-B) L, rh θ l := by
          simp only [← mul_sum, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := by
          unfold gerr
          have s1 := sum_rh hθ'1 A A
          have s2 := sum_rh hθ B L
          have s3 : ((Ioc (-A) A).card : ℝ) ≤ 2 * (a + 1) * B := by
            rw [card_Ioc_real (by linarith)]
            have : (A : ℝ) ≤ (a + 1) * B := by exact_mod_cast hAa
            push_cast; linarith
          have s4 : 0 ≤ ∑ l ∈ Ioc (-B) L, rh θ l := sum_nonneg fun _ _ => rh_nonneg _ _
          gcongr
  calc _ ≤ E2 U V (fun w w' => (Jm f κ e B c w w' : ℝ)) + E2 U V (fun w w' => (Tr (Jm f κ e B c w w') w w' : ℝ)) := by
        have e1 : E2 U V (fun w w' => (Tr (Jm f κ e B c w w') w w' : ℝ)) = mT U V f κ e B L + ∑ z ∈ Ioc (-A) A, ∑ l ∈ Ioc (-B) L,
            E2 U V (fun w w' => (ii (Pre f κ e c z w w') - st z) * (ii (Row f κ e c z l w w') - ii (Row f κ e c (z - 1) l w w'))) := by
          simp only [expand]
          rw [E2_add, mean0, E2_sum]
          congr 1
          exact sum_congr rfl fun z _ => E2_sum _ _
        rw [e1]
        have := (abs_le.1 bound).1
        linarith
    _ = E2 U V fun w w' => (Jm f κ e B c w w' : ℝ) + Tr (Jm f κ e B c w w') w w' := (E2_add _ _).symm
    _ ≤ _ := E2_mono fun w w' => by exact_mod_cast hrec w w'

set_option maxHeartbeats 1000000 in
/-- **The greedy comparison.** `a + 2` equal rows, with total offset at most `τ` up to exceptions of probability `ε`. -/
theorem greedy (h : Nest V B L f) (hr : Room a U.card V.card B L κ e τ p₁ R) (hU : 0 < U.card) {θ ε : ℝ} (hθ : 1 ≤ θ)
    (hE : ∀ l, -B < l → l ≤ L → err U V f κ e l ≤ rh θ l ^ 2) (hE' : ∀ l ≤ 0, err U V f κ e l ≤ rh θ l ^ 2) (hε : 0 ≤ ε)
    (hT : ∀ c c' : ℕ, c + c' = a → ∀ z : ℤ, |z| ≤ (c + 1) * B → E2 U V (fun w w' => ii (Pre f κ e c z w w' ∧ Suf f κ e c' (τ + 1 - z) w w')) ≤ ε) :
    (a + 2) * mT U V f κ e B L ≤ τ + a * gerr a U.card p₁ θ ε τ B + R ^ 2 * ε := by
  have hB := hr.hB
  have hLB := hr.hLB
  have hL := hr.hL
  have hR := hr.hR
  have hτ := abs_nonneg τ
  obtain ⟨τ1, τ2⟩ := abs_le.1 (le_refl |τ|)
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have haB : 0 ≤ (a : ℤ) * B := by positivity
  have hR0 : 0 ≤ R := (hr.ints 0 (by omega)).2.2.2.2.2.2.2
  have first : E2 U V (fun w w' => (Jm f κ e B 0 w w' : ℝ)) = mT U V f κ e B L := by
    unfold mT
    congr 1; funext w w'
    have : Jm f κ e B 0 w w' = cut (fun l => Pre f κ e 0 l w w') (-B) L := by
      unfold Jm cut
      simp only [Nat.cast_zero, zero_add, one_mul]
      congr 2
      refine congrArg _ ?_
      ext l
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by by_contra hc; exact h.top l _ _ (by linarith) h3⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by linarith⟩, h3⟩
    rw [this]
  have ind : ∀ c ≤ a, (c + 1) * mT U V f κ e B L - c * gerr a U.card p₁ θ ε τ B ≤ E2 U V fun w w' => (Jm f κ e B c w w' : ℝ) := by
    intro c
    induction c with
    | zero => intro _; rw [first]; simp
    | succ c ih =>
      intro hc
      have := next_mean h hr hU hθ hE hE' hε hT hc
      have := ih (by omega)
      push_cast; linarith
  set A : ℤ := (a + 1) * B with hA
  have hA0 : 0 ≤ A := by positivity
  let Ts : Od U → Od V → ℤ := fun w w' => cut (fun l => Suf f κ e 0 l w w') (-B) L
  have last : ∀ w w', (Jm f κ e B a w w' : ℝ) + Ts w w' ≤ τ + R * ∑ z ∈ Icc (-A) A, ii (Pre f κ e a z w w' ∧ Suf f κ e 0 (τ + 1 - z) w w') := by
    intro w w'
    set J := Jm f κ e B a w w' with hJ
    have hJa : |J| ≤ A := Jm_abs hB a w w'
    obtain ⟨j1, j2⟩ := abs_le.1 hJa
    have t1 : -B ≤ Ts w w' := cut_ge _ _ _
    have t2 : Ts w w' ≤ L := cut_le _ (by linarith)
    have s0 : 0 ≤ ∑ z ∈ Icc (-A) A, ii (Pre f κ e a z w w' ∧ Suf f κ e 0 (τ + 1 - z) w w') := sum_nonneg fun _ _ => ii_nonneg _
    have hR0r : (0 : ℝ) ≤ R := by exact_mod_cast hR0
    by_cases hs : J + Ts w w' ≤ τ
    · have : (J : ℝ) + Ts w w' ≤ τ := by exact_mod_cast hs
      have := mul_nonneg hR0r s0
      linarith
    · push Not at hs
      have h1 : Pre f κ e a J w w' := cut_self (pre_step h hr le_rfl w w') (by linarith) (pre_bot h hr le_rfl w w')
      have h2 : Suf f κ e 0 (τ + 1 - J) w w' := by
        by_cases hlow : τ + 1 - J ≤ -B
        · exact h.bot _ _ _ hlow
        · push Not at hlow
          exact (le_cut (suf_step h hr w w') hlow (by linarith)).1 (by show _ ≤ Ts w w'; linarith)
      have h3 : 1 ≤ ∑ z ∈ Icc (-A) A, ii (Pre f κ e a z w w' ∧ Suf f κ e 0 (τ + 1 - z) w w') := by
        rw [← ii_true (⟨h1, h2⟩ : Pre f κ e a J w w' ∧ Suf f κ e 0 (τ + 1 - J) w w')]
        exact single_le_sum (f := fun z => ii (Pre f κ e a z w w' ∧ Suf f κ e 0 (τ + 1 - z) w w')) (fun _ _ => ii_nonneg _) (mem_Icc.2 ⟨j1, j2⟩)
      have h4 : (J : ℝ) + Ts w w' ≤ τ + R := by
        have : J + Ts w w' ≤ τ + R := by linarith
        exact_mod_cast this
      nlinarith
  have sufm : E2 U V (fun w w' => (Ts w w' : ℝ)) = mT U V f κ e B L := by
    rw [mT_eq]
    simp only [Ts, cut_cast]
    rw [E2_add, E2_const, E2_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun l hl => suf_mean hr ?_
    have := mem_Ioc.1 hl
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have tot := E2_mono last
  rw [E2_add, sufm, E2_add, E2_const, E2_mul, E2_sum] at tot
  have hs : ∑ z ∈ Icc (-A) A, E2 U V (fun w w' => ii (Pre f κ e a z w w' ∧ Suf f κ e 0 (τ + 1 - z) w w')) ≤ R * ε := by
    refine (sum_le_sum fun z hz => hT a 0 (by omega) z (abs_le.2 (mem_Icc.1 hz))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hε
    have : ((Icc (-A) A).card : ℤ) ≤ R := by
      have e1 : 2 * ((a : ℤ) + 2) * B = 2 * A + 2 * B := by rw [hA]; ring
      rw [Int.card_Icc]; omega
    exact_mod_cast this
  have := ind a le_rfl
  have := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ R by exact_mod_cast hR0)
  nlinarith

end Last
