module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import BollobasThomason.Statements
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
open Finset
namespace BollobasThomason
variable {V : Type*} [DecidableEq V]

/-- Failure probability when the test marker competes with the remaining points X.
B is the set already exposed. -/
def risk (b : Finset V → ℝ) (X B : Finset V) : ℝ :=
  (b B + ∑ x ∈ X.attach, risk b (X.erase x.val) (insert x.val B)) / (X.card + 1 : ℝ)
termination_by X.card
decreasing_by exact card_erase_lt_of_mem x.property

variable (b : Finset V → ℝ) (X B : Finset V)

theorem exposeFirst :
    (X.card + 1 : ℝ) * risk b X B =
      b B + ∑ x ∈ X, risk b (X.erase x) (insert x B) := by
  rw [risk, ← sum_attach X (fun x => risk b (X.erase x) (insert x B))]
  exact mul_div_cancel₀ _ (by positivity)

@[simp] theorem risk_empty : risk b ∅ B = b B := by
  simpa using exposeFirst b ∅ B

lemma erase_size {X : Finset V} {x : V} (hx : x ∈ X) :
    ((X.erase x).card : ℝ) + 1 = X.card := by
  exact_mod_cast card_erase_add_one hx

theorem risk_forced {x : V} (hx : x ∈ X) (hb : x ∈ B) :
    risk b X B = risk b (X.erase x) B := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    have h := exposeFirst b X B
    rw [← add_sum_erase _ _ hx, insert_eq_of_mem hb] at h
    have e : (∑ y ∈ X.erase x, risk b (X.erase y) (insert y B)) =
        ∑ y ∈ X.erase x, risk b ((X.erase x).erase y) (insert y B) := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨hne, hmem⟩ := mem_erase.mp hy
      rw [erase_right_comm]
      exact ih _ (erase_ssubset hmem) _ (mem_erase.mpr ⟨hne.symm,hx⟩) (mem_insert_of_mem hb)
    rw [e] at h
    have g := exposeFirst b (X.erase x) B
    rw [erase_size hx] at g
    apply mul_left_cancel₀ (show (X.card : ℝ) + 1 ≠ 0 by positivity)
    linarith

lemma swap_erase (f : V → V → ℝ) :
    ∑ x ∈ X, ∑ y ∈ X.erase x, f x y = ∑ y ∈ X, ∑ x ∈ X.erase y, f x y := by
  have e (x : V) : X.erase x = X.filter (· ≠ x) := by ext y; simp [and_comm]
  simp only [e, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [ne_comm (a := y)]

theorem exposeLast :
    ∑ x ∈ X, risk b (X.erase x) B = (X.card + 1 : ℝ) * risk b X B - b (B ∪ X) := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | h
    · simp
    have hn : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr h
    apply mul_left_cancel₀ hn.ne'
    rw [mul_sum]
    calc
      _ = ∑ x ∈ X, (b B + ∑ y ∈ X.erase x, risk b ((X.erase x).erase y) (insert y B)) := by
        apply sum_congr rfl
        intro x hx
        simpa only [erase_size hx] using exposeFirst b (X.erase x) B
      _ = (X.card : ℝ) * b B + ∑ y ∈ X, ((X.card : ℝ) * risk b (X.erase y) (insert y B) - b (B ∪ X)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, swap_erase]
        congr 1
        apply sum_congr rfl
        intro y hy
        have u : insert y B ∪ X.erase y = B ∪ X := by
          ext z
          simp only [mem_union, mem_insert, mem_erase]
          by_cases hz : z = y
          · simp [hz, hy]
          · simp [hz]
        simp_rw [fun x => @erase_right_comm V _ x y X]
        rw [ih _ (erase_ssubset hy), erase_size hy, u]
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, exposeFirst]
        ring

lemma risk_nonneg (hb : ∀ S, 0 ≤ b S) : 0 ≤ risk b X B := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    rw [risk]
    exact div_nonneg (add_nonneg (hb _) (sum_nonneg fun x _ =>
      ih _ (erase_ssubset x.property) _)) (by positivity)

lemma risk_anti (hb : Antitone b) : Antitone (risk b X) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro A B h
    rw [risk, risk]
    exact div_le_div_of_nonneg_right (add_le_add (hb h) (sum_le_sum fun x _ =>
      ih _ (erase_ssubset x.property) (insert_subset_insert _ h))) (by positivity)

open scoped Classical
variable {J : Type*}

/-- A bad set costs one unit, a good set costs zero. -/
def bad (G : Finset V → Prop) (B : Finset V) : ℝ := if G B then 0 else 1

omit [DecidableEq V] in
theorem bad_nonneg (G : Finset V → Prop) (B : Finset V) : 0 ≤ bad G B := by
  unfold bad
  split <;> simp

omit [DecidableEq V] in
theorem bad_anti {G : Finset V → Prop} (hg : Monotone G) : Antitone (bad G) := by
  intro A B h
  by_cases ha : G A
  · simp [bad, ha, show G B from hg h ha]
  · unfold bad
    rw [ite_eq_right ha]
    split <;> simp

/-- Allocation for arbitrary seeds, including an impossible or already met test. -/
theorem allocation (G : Finset V → Prop) (I : Finset J) (A : J → Finset V)
    (h : ∑ j ∈ I, risk (bad G) X (A j) < 1) :
    ∃ C : J → Finset V, (∀ j ∈ I, C j ⊆ X ∧ G (A j ∪ C j)) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j) := by
  induction X using Finset.strongInductionOn generalizing A with
  | _ X ih =>
    by_cases done : ∀ i ∈ I, G (A i)
    · exact ⟨fun _ => ∅, fun j hj => by simp [done j hj], by simp⟩
    push Not at done
    obtain ⟨i, hi, fail⟩ := done
    let F (x : V) (j : J) := if j = i then insert x (A j) else A j
    have step (j : J) :
        (∑ x ∈ X, risk (bad G) (X.erase x) (F x j)) ≤
        (X.card + 1 : ℝ) * risk (bad G) X (A j) - (if j = i then 1 else 0) := by
      by_cases hj : j = i
      · subst j
        simp only [F, ite_true, exposeFirst, show bad G (A i) = 1 by simp [bad, fail]]
        linarith
      · simp only [F, ite_eq_right hj, exposeLast]
        exact sub_le_sub_left (bad_nonneg _ _) _
    obtain ⟨x,hx,low⟩ : ∃ x ∈ X, ∑ j ∈ I, risk (bad G) (X.erase x) (F x j) < 1 := by
      by_contra! hn
      have a := sum_le_sum hn
      rw [sum_comm (s := X) (t := I)] at a
      have d := a.trans (sum_le_sum (fun j (_ : j ∈ I) => step j))
      rw [sum_sub_distrib, ← mul_sum] at d
      simp [hi] at d
      linarith [mul_lt_mul_of_pos_left h (show 0 < (X.card : ℝ) + 1 by positivity)]
    obtain ⟨C,hc,hd⟩ := ih _ (erase_ssubset hx) (F x) low
    refine ⟨fun j => if j = i then insert x (C j) else C j, ?_, ?_⟩
    · intro j hj
      obtain ⟨sub,good⟩ := hc j hj
      have ss := sub.trans (erase_subset x X)
      by_cases he : j = i
      · subst j
        simp only [F, ite_true, insert_union, union_insert] at good ⊢
        exact ⟨insert_subset hx ss, good⟩
      · simpa only [F, ite_eq_right he] using And.intro ss good
    · intro j hj l hl ne
      have nn (a : J) (ha : a ∈ I) : x ∉ C a :=
        fun hm => notMem_erase x X ((hc a ha).1 hm)
      have d := hd j hj l hl ne
      by_cases hji : j = i
      · subst j
        simp [Ne.symm ne, disjoint_insert_left, nn l hl, d]
      · by_cases hli : l = i
        · subst l
          simp [hji, disjoint_insert_right, nn j hj, d]
        · simp [hji, hli, d]
end BollobasThomason
