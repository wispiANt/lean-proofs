module

public import BollobasScott.Basic
public import BollobasScott.RankFourFull.LeafCost

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ}

/-- A column contains precisely the simple edges with the specified hub core.
A is the ordinary set, U the fast set and M the witness family. -/
def column (L : Hypergraph ι) (A a : Finset ι) :=
  L.filter fun e => e \ A = a

def columnWeight (L : Hypergraph ι) (A a : Finset ι) :=
  target 2 (column L A a)

variable {L M : Hypergraph ι} {A U : Finset ι}
omit [Fintype ι] in
theorem column_cap
    (leaf : ∀ e ∈ L, (e ∩ A).card = 1 ∧ e ∩ A ⊆ A \ U)
    (count : (A \ U).card ≤ 2*M.card) (a : Finset ι) :
    (column L A a).card ≤ 2*M.card := by
  have mem : ∀ e ∈ column L A a, e ∩ A ∈ (A \ U).image (fun i => ({i} : Finset ι)) := by
    intro e he
    obtain ⟨c,sub⟩ := leaf e (mem_filter.mp he).1
    obtain ⟨i,eq⟩ := card_eq_one.mp c
    exact mem_image.mpr ⟨i,sub (by rw [eq]; simp),eq.symm⟩
  refine le_trans (card_le_card_of_injOn (fun e => e ∩ A) mem ?_) (card_image_le.trans count)
  intro e he f hf eq
  dsimp only at eq
  have eq' : e \ A = f \ A := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
  rw [← sdiff_union_inter e A,← sdiff_union_inter f A,eq,eq']

omit [Fintype ι] in
lemma columnWeight_nn (L : Hypergraph ι) (A a : Finset ι) : 0 ≤ columnWeight L A a := by
  exact sum_nonneg fun _ _ => by positivity

omit [Fintype ι] in
theorem column_caps
    (leaf : ∀ e ∈ L, (e ∩ A).card = 1 ∧ e ∩ A ⊆ A \ U)
    (count : (A \ U).card ≤ 2*M.card) (rank : ∀ e ∈ M, e.card ≤ 4) :
    (∀ i, columnWeight L A {i} ≤ 8 * target 2 M) ∧
    (∀ a, a.card = 3 → columnWeight L A a ≤ 2 * target 2 M) := by
  have h : (M.card : ℝ) ≤ 16 * target 2 M := by
    calc
      _ = ∑ _e ∈ M, (1:ℝ) := by simp
      _ ≤ _ := by
        rw [target,mul_sum]
        refine sum_le_sum fun e he => ?_
        have p := rank e he
        rw [Nat.cast_ofNat,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) p).trans (by norm_num)
  have col (a : Finset ι) : columnWeight L A a =
      (column L A a).card * (1 / (2:ℝ) ^ (a.card+1)) := by
    unfold columnWeight target
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hel,eq⟩ := mem_filter.mp he
    have r := card_sdiff_add_card_inter e A
    rw [eq,(leaf e hel).1] at r
    rw [r,Nat.cast_ofNat]
  have c (a : Finset ι) : ((column L A a).card : ℝ) ≤ 2*M.card := by
    exact_mod_cast column_cap leaf count a
  constructor
  · intro i
    rw [col,card_singleton]
    linarith only [h,c {i}]
  · intro a ha
    rw [col,ha]
    linarith only [h,c a]

omit [Fintype ι] in
lemma sum_columns {J : Type} [Fintype J] (L : Hypergraph ι) (A : Finset ι)
    (a : J → Finset ι) (n : ℕ) (inj : Function.Injective a)
    (spec : ∀ c, c.card = n ↔ ∃ j, a j = c)
    (g : Finset ι → ℝ) :
    (∑ j, columnWeight L A (a j) * g (a j)) =
      ∑ e ∈ L, if (e \ A).card = n then (1:ℝ) / (2:ℕ)^e.card * g (e \ A) else 0 := by
  classical
  simp only [columnWeight,target,column,sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split
  next hn =>
    obtain ⟨j,eq⟩ := (spec _).mp hn
    rw [sum_eq_single j]
    · simp [eq]
    · intro k _ ne
      rw [ite_eq_right (fun h => ne (inj (h.symm.trans eq.symm))),zero_mul]
    · simp
  next hn =>
    refine sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun h => hn ((spec _).mpr ⟨j,h.symm⟩)),zero_mul]

theorem Fixed.even_leaf (h : Fixed u μ) (sym : ∀ s, μ (reverse s) = μ s)
    (odd : ∀ s, u (reverse s) = -u s) (mono : ∀ i s, 0 ≤ deriv i u s)
    {b : ℝ} (hb : 16/5*moment μ u ≤ b)
    {a : Finset ι} (size : a.card = 0 ∨ a.card = 2) :
    leafExcess μ u b a ≤ 0 := by
  rcases size with z|two
  · rw [card_eq_zero.mp z,leaf_formula h sym odd]
    have eq (s : State ι) : ((1:ℝ) * (1+u s) + 1 * (1-u s))/2 - 1 = 0 := by ring
    simp only [hubFactor,prod_empty,eq,mean,mul_zero,sum_const_zero]
    linarith only [hb,h.pos]
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp two
  rw [eq,leaf_double h sym odd b ij]
  exact sub_nonpos.mpr ((h.double mono ij).2.trans hb)

/-- All slow one-ordinary-vertex edges of a simple hypergraph, including bare
singletons and two-hub extensions. The three savings refer to the same W. -/
theorem Fixed.pay_slow_leaves (h : Fixed u μ)
    (sym : ∀ s, μ (reverse s) = μ s) (odd : ∀ s, u (reverse s) = -u s)
    (mono : ∀ i s, 0 ≤ deriv i u s)
    (leaf : ∀ e ∈ L, (e ∩ A).card = 1 ∧ e ∩ A ⊆ A \ U)
    (count : (A \ U).card ≤ 2*M.card)
    (rank : ∀ e ∈ M, e.card ≤ 4) (rl : ∀ e ∈ L, e.card ≤ 4)
    {b W : ℝ} (hb : 16/5*moment μ u ≤ b)
    (save₁ : 295/1000*target 2 M ≤ W)
    (save₂ : (313/1000-2/5*(b-16/5*moment μ u))*target 2 M ≤ W)
    (save₃ : (16/25+8*(2*moment μ u/(16/25)-b))*target 2 M ≤ W) :
    (∑ e ∈ L, (1:ℝ)/(2:ℕ)^e.card * leafExcess μ u b (e \ A)) ≤ W := by
  classical
  let J := {a : Finset ι // a.card = 3}
  let tr : J → Finset ι := fun j => j.val
  have three (j : J) : (tr j).card = 3 := j.property
  choose f g k dist using fun j => card_eq_three.mp (three j)
  have repr (j : J) := (dist j).2.2.2
  have inj : Set.InjOn (fun j => ({f j,g j,k j} : Finset ι)) ↑(univ : Finset J) := by
    intro i _ j _ eq
    exact Subtype.ext ((repr i).trans (eq.trans (repr j).symm))
  obtain ⟨one,threeCap⟩ := column_caps leaf count rank
  have bill := h.pay_distinct_leaves univ f g k (fun j => columnWeight L A (tr j))
    mono (fun j _ => ⟨(dist j).1,(dist j).2.1,(dist j).2.2.1⟩) inj
    (fun i => columnWeight L A {i}) (fun i => ⟨columnWeight_nn _ _ _,one i⟩)
    (fun j _ => ⟨columnWeight_nn _ _ _,threeCap _ (three j)⟩)
    (sum_nonneg (fun _ _ => by positivity)) hb save₁ save₂ save₃
  let cost := leafExcess μ u b
  have cols :
      (∑ i, columnWeight L A {i} * cost {i}) +
        (∑ j, columnWeight L A (tr j) * cost (tr j)) ≤ W := by
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) bill
    · exact sum_congr rfl fun i _ => by rw [show cost {i} = _ from leaf_single h sym odd b i]
    · refine sum_congr rfl fun j _ => ?_
      have eq : cost (tr j) = linearCost μ u (f j) (g j) (k j) +
          cubicCov μ u (f j) (g j) (k j) - b := by
        rw [repr j]
        exact leaf_triple h sym odd b (dist j).1 (dist j).2.1 (dist j).2.2.1
      rw [eq]
  have spec (a : Finset ι) : a.card = 3 ↔ ∃ j, tr j = a :=
    ⟨fun e => ⟨⟨a,e⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact three j⟩
  rw [sum_columns L A (fun i => {i}) 1 (by intro i j eq; simpa using eq)
    (fun a => by simpa only [eq_comm] using (card_eq_one (s := a))) cost,
    sum_columns L A tr 3 (fun _ _ => Subtype.ext) spec cost,← sum_add_distrib] at cols
  refine le_trans (sum_le_sum fun e he => ?_) cols
  by_cases c : (e \ A).card = 1
  · rw [ite_eq_left c,ite_eq_right (by omega : ¬ (e \ A).card = 3),add_zero]
  rw [ite_eq_right c,zero_add]
  split
  · exact le_rfl
  next ne =>
    have bound := card_sdiff_add_card_inter e A
    have size := rl e he
    have single := (leaf e he).1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (h.even_leaf sym odd mono hb (by omega))

end
end BollobasScott.RankFour.Full
