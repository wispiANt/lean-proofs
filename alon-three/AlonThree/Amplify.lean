module

public import AlonThree.Coupling
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplification over independent layouts

All bounds use explicit finite products and finite sums of masses.
Physical loss lists may affect all schedules. Only after fixing these
lists are the random layout coordinates used as independent trials.
-/

namespace AlonThree.Amplify
open Finset Real

variable {C Ω : Type} [Fintype C] [Fintype Ω] [DecidableEq C] [DecidableEq Ω]

/-- Weight of a joint outcome for independent coordinates. -/
noncomputable def weight (p : C → Ω → ℝ) (w : C → Ω) : ℝ :=
  ∏ c, p c (w c)

omit [Fintype Ω] [DecidableEq C] [DecidableEq Ω] in
theorem weight_nonneg {p : C → Ω → ℝ} (hp : ∀ c w, 0 ≤ p c w) (w : C → Ω) :
    0 ≤ weight p w := prod_nonneg fun _ _ => hp _ _

omit [DecidableEq Ω] in
theorem weight_total {p : C → Ω → ℝ} (ht : ∀ c, ∑ w, p c w = 1) :
    ∑ w, weight p w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [ht]

def rect (E : C → Finset Ω) : Finset (C → Ω) :=
  univ.filter fun w => ∀ c, w c ∈ E c

@[simp] theorem mem_rect {E : C → Finset Ω} {w : C → Ω} :
    w ∈ rect E ↔ ∀ c, w c ∈ E c := by simp [rect]

theorem rect_mass (p : C → Ω → ℝ) (E : C → Finset Ω) :
    ∑ w ∈ rect E, weight p w = ∏ c, ∑ a ∈ E c, p c a := by
  have eq (c : C) : ∑ a ∈ E c, p c a = ∑ a, if a ∈ E c then p c a else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [eq]
  rw [Fintype.prod_sum, rect, sum_filter]
  apply sum_congr rfl
  intro w _
  split
  · rename_i h
    exact prod_congr rfl fun c _ => (ite_eq_left (h c)).symm
  · rename_i h
    push Not at h
    obtain ⟨c, hc⟩ := h
    exact (prod_eq_zero (mem_univ c) (by simp [hc])).symm

/-- The event that at least h distinct coordinates encounter their local
bad event. -/
def many (h : ℕ) (E : C → Finset Ω) : Finset (C → Ω) :=
  univ.filter fun w => h ≤ (univ.filter fun c => w c ∈ E c).card

@[simp] theorem mem_many {h : ℕ} {E : C → Finset Ω} {w : C → Ω} :
    w ∈ many h E ↔ h ≤ (univ.filter fun c => w c ∈ E c).card := by simp [many]

theorem many_mass (p : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (E : C → Finset Ω) {ε : ℝ}
    (hE : ∀ c, ∑ w ∈ E c, p c w ≤ ε) (h : ℕ) :
    ∑ w ∈ many h E, weight p w ≤ ((Fintype.card C).choose h : ℝ) * ε^h := by
  let K := powersetCard h (univ : Finset C)
  let R (A : Finset C) := rect fun c => if c ∈ A then E c else univ
  have sub : many h E ⊆ K.biUnion R := by
    intro w hw
    obtain ⟨A, ha, card⟩ := exists_subset_card_eq (mem_many.mp hw)
    refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, card⟩, mem_rect.mpr ?_⟩
    intro c
    by_cases hc : c ∈ A
    · simpa [hc] using (mem_filter.mp (ha hc)).2
    · simp [hc]
  have bd (A : Finset C) (ha : A ∈ K) : ∑ w ∈ R A, weight p w ≤ ε^h := by
    unfold R
    rw [rect_mass]
    have card := (mem_powersetCard.mp ha).2
    calc
      _ ≤ ∏ c : C, if c ∈ A then ε else 1 := by
        refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hp _ _) ?_
        intro c _
        by_cases hc : c ∈ A
        · simpa [hc] using hE c
        · simp [hc, ht]
      _ = ε^h := by rw [← prod_filter]; simp [card]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => weight_nonneg hp _)).trans ?_
  simpa only [K, card_powersetCard, card_univ] using
    menu_bound (weight p) (weight_nonneg hp) K R bd

theorem two_le_exp : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ)^n ≤ exp n := by
  have le := pow_le_pow_left₀ (by norm_num) two_le_exp n
  rwa [← exp_natCast_mul, mul_one] at le

/-- The exponent cost accounts for enumerating the subsets of bad coordinates. -/
theorem many_exp (p : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (E : C → Finset Ω) {x : ℝ}
    (hE : ∀ c, ∑ w ∈ E c, p c w ≤ exp (-x)) (h : ℕ) {cost : ℝ}
    (hc : ((Fintype.card C).choose h : ℝ) ≤ exp cost) :
    ∑ w ∈ many h E, weight p w ≤ exp (cost - h * x) := by
  refine (many_mass p hp ht E hE h).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ exp (-x)^h)).trans_eq ?_
  rw [← exp_natCast_mul, ← exp_add, mul_neg, sub_eq_add_neg]

/-- Apply the coarse subset bound to the physical spoil events. -/
theorem spoil (p : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (E : C → Finset Ω) {x : ℝ}
    (hE : ∀ c, ∑ w ∈ E c, p c w ≤ exp (-x)) (h : ℕ) :
    ∑ w ∈ many h E, weight p w ≤ exp (Fintype.card C - h * x) := by
  apply many_exp p hp ht E hE h
  exact le_trans (by exact_mod_cast Nat.choose_le_two_pow (Fintype.card C) h)
    (two_pow_le_exp _)

omit [Fintype C] [DecidableEq C] in
/-- Enumerating all marked presentations uses at most half the child exponent. -/
theorem menu (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (M : Finset C) (bad : C → Finset Ω) {x : ℝ} {W : ℕ}
    (hb : ∀ i ∈ M, ∑ w ∈ bad i, p w ≤ 2 * exp (-x))
    (hc : M.card ≤ 2^(3*W)) (hx : 2 * (3 * (W : ℝ) + 1) ≤ x) :
    ∑ w ∈ M.biUnion bad, p w ≤ exp (-(x / 2)) := by
  refine (menu_bound p hp M bad hb).trans ?_
  have le : (M.card : ℝ) * 2 ≤ exp (3 * (W : ℝ) + 1) := by
    have h : (M.card : ℝ) * 2 ≤ (2 : ℝ)^(3*W+1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
    exact h.trans (by simpa using two_pow_le_exp (3*W+1))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith

/-- The simpler T^h bound for the number of subsets suffices here,
since the child exponent dominates six times the logarithm of T. -/
theorem units (p : C → Ω → ℝ) (hp : ∀ c w, 0 ≤ p c w)
    (ht : ∀ c, ∑ w, p c w = 1) (E : C → Finset Ω) {x : ℝ}
    (hE : ∀ c, ∑ w ∈ E c, p c w ≤ exp (-(x / 2))) (h : ℕ)
    (hc : (Fintype.card C : ℝ) ≤ exp (x / 6)) :
    ∑ w ∈ many h E, weight p w ≤ exp (-(h * x / 3)) := by
  have cost : ((Fintype.card C).choose h : ℝ) ≤ exp (h * (x / 6)) := by
    rw [exp_natCast_mul]
    exact (show ((Fintype.card C).choose h : ℝ) ≤ (Fintype.card C : ℝ)^h
      by exact_mod_cast Nat.choose_le_pow (Fintype.card C) h).trans
        (pow_le_pow_left₀ (by positivity) hc h)
  refine (many_exp p hp ht E hE h cost).trans_eq ?_
  congr 1
  ring

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Given the physical losses, schedules use disjoint sets of random
permutations. A failure requires h unsuccessful units in every schedule. -/
theorem schedules (p : S → C → Ω → ℝ) (hp : ∀ s c w, 0 ≤ p s c w)
    (ht : ∀ s c, ∑ w, p s c w = 1) (E : S → C → Finset Ω) {x : ℝ}
    (hE : ∀ s c, ∑ w ∈ E s c, p s c w ≤ exp (-(x / 2))) (h : ℕ)
    (hc : (Fintype.card C : ℝ) ≤ exp (x / 6)) :
    ∑ w ∈ rect (fun s => many h (E s)), weight (fun s => weight (p s)) w ≤
      exp (-(Fintype.card S * (h : ℝ) * x / 3)) := by
  rw [rect_mass]
  calc
    _ ≤ ∏ _ : S, exp (-(h * x / 3)) :=
      prod_le_prod₀ (fun s _ => sum_nonneg fun _ _ => weight_nonneg (hp s) _)
        (fun s _ => units _ (hp s) (ht s) _ (hE s) h hc)
    _ = _ := by rw [prod_const, card_univ, ← exp_natCast_mul]; congr 1; ring

theorem two_losses {a b x : ℝ} (hx : 1 ≤ x) (ha : 2 * x ≤ a) (hb : 2 * x ≤ b) :
    exp (-a) + exp (-b) ≤ exp (-x) := by
  calc
    _ ≤ exp (-(2*x)) + exp (-(2*x)) :=
      add_le_add (exp_le_exp.mpr (neg_le_neg ha)) (exp_le_exp.mpr (neg_le_neg hb))
    _ = 2 * exp (-(2*x)) := by ring
    _ ≤ exp 1 * exp (-(2*x)) := mul_le_mul_of_nonneg_right two_le_exp (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

variable {L : Type} [Fintype L] [DecidableEq L]

omit [DecidableEq Ω] in
/-- Average over layout choices independently of physical losses.
Outside the exceptional physical losses, the set of failing layouts
is controlled separately for each physical outcome. -/
theorem condition_and_fix [Nonempty Ω] (q : L → ℝ) (p : Ω → ℝ)
    (hq : ∀ l, 0 ≤ q l) (tq : ∑ l, q l = 1) (hp : ∀ w, 0 < p w) (tp : ∑ w, p w = 1)
    (spoiled : Finset L) (fails : Ω → Finset L) {a b : ℝ}
    (hs : ∑ l ∈ spoiled, q l ≤ a)
    (hf : ∀ l ∉ spoiled, ∑ w with l ∈ fails w, p w ≤ b) (hb : 0 ≤ b) :
    ∃ w, ∑ l ∈ fails w, q l ≤ a + b := by
  apply fix_layout p (fun w => ∑ l ∈ fails w, q l) hp tp
  calc
    _ = ∑ l, q l * ∑ w with l ∈ fails w, p w := by
      have ef (w : Ω) : ∑ l ∈ fails w, q l = ∑ l, if l ∈ fails w then q l else 0 := by
        rw [← sum_filter]; simp
      simp_rw [ef, mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun w _ => ?_
      by_cases hl : l ∈ fails w <;> simp [hl, mul_comm]
    _ ≤ ∑ l, ((if l ∈ spoiled then q l else 0) + q l * b) := by
      refine sum_le_sum fun l _ => ?_
      by_cases hl : l ∈ spoiled
      · rw [ite_eq_left hl]
        have ht : ∑ w with l ∈ fails w, p w ≤ 1 :=
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => (hp _).le)).trans_eq tp
        exact (mul_le_of_le_one_right (hq l) ht).trans
          (le_add_of_nonneg_right (mul_nonneg (hq l) hb))
      · rw [ite_eq_right hl, zero_add]
        exact mul_le_mul_of_nonneg_left (hf l hl) (hq l)
    _ ≤ a + b := by
      rw [sum_add_distrib, ← sum_mul, tq, one_mul, ← sum_filter]
      simpa using hs

/-- The one-level probability gain. The menu and the bad-ordering sets may
depend arbitrarily on the entire physical loss outcome. The per-presentation
input is the conclusion of count_coupling. A unit discarded due to spoilage
can be given an empty menu. -/
theorem gain {J : Type} [Nonempty Ω]
    (q : L → ℝ) (hq : ∀ l, 0 ≤ q l) (tq : ∑ l, q l = 1)
    (p : S → C → Ω → ℝ) (hp : ∀ s c w, 0 < p s c w)
    (ht : ∀ s c, ∑ w, p s c w = 1)
    (spoiled : Finset L) (fails : (S → C → Ω) → Finset L)
    (M : L → S → C → Finset J) (bad : L → S → C → J → Finset Ω)
    {h W : ℕ} {x child : ℝ}
    (hs : ∑ l ∈ spoiled, q l ≤ exp (-(2 * x)))
    (hm : ∀ l ∉ spoiled, ∀ s c, (M l s c).card ≤ 2^(3*W))
    (hb : ∀ l ∉ spoiled, ∀ s c, ∀ j ∈ M l s c,
      ∑ w ∈ bad l s c j, p s c w ≤ 2 * exp (-child))
    (obstruction : ∀ w l, l ∉ spoiled → l ∈ fails w → ∀ s,
      h ≤ (univ.filter fun c => w s c ∈ (M l s c).biUnion (bad l s c)).card)
    (hmenu : 2 * (3 * (W : ℝ) + 1) ≤ child)
    (hc : (Fintype.card C : ℝ) ≤ exp (child / 6))
    (ha : 2 * x ≤ Fintype.card S * (h : ℝ) * child / 3) (hx : 1 ≤ x) :
    ∃ w, ∑ l ∈ fails w, q l ≤ exp (-x) := by
  let P := weight (fun s => weight (p s))
  have pos (w : S → C → Ω) : 0 < P w :=
    prod_pos fun s _ => prod_pos fun c _ => hp s c _
  have total : ∑ w, P w = 1 := weight_total (fun s => weight_total (ht s))
  let a := Fintype.card S * (h : ℝ) * child / 3
  have conditional (l : L) (hl : l ∉ spoiled) :
      ∑ w with l ∈ fails w, P w ≤ exp (-a) := by
    let E (s : S) (c : C) := (M l s c).biUnion (bad l s c)
    have sub : (univ.filter fun w => l ∈ fails w) ⊆ rect (fun s => many h (E s)) := by
      intro w hw
      exact mem_rect.mpr fun s => mem_many.mpr (obstruction w l hl (mem_filter.mp hw).2 s)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => (pos w).le)).trans ?_
    exact schedules p (fun s c w => (hp s c w).le) ht E
      (fun s c => menu _ (fun w => (hp s c w).le) _ _ (hb l hl s c) (hm l hl s c) hmenu) h hc
  obtain ⟨w, hw⟩ := condition_and_fix q P hq tq pos total spoiled fails hs conditional
    (exp_pos _).le
  exact ⟨w, hw.trans (two_losses hx le_rfl ha)⟩

end AlonThree.Amplify
