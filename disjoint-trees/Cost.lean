module
public import Row
public import Reduction

@[expose] public noncomputable section
namespace Shore
open Finset Module
attribute [local instance] words
variable {X Y : Type*} {n p q : ℕ}
  [Fintype X] [Fintype Y] [DecidableEq X]
  (G : X → Y → Prop) [DecidableRel G] (v : Y → Vec n)

abbrev allRows (X : Type*) [Fintype X] : List X := univ.toList
abbrev Orders (X : Type*) [Fintype X] := OrderWord (allRows X)
abbrev Test (X Y : Type*) (p : ℕ) := X → Y → Set X → Family Y p

def cost (P : Test X Y p) : ℚ :=
  ∑ l : Orders X, ∑ x, ∑ y, if G x y then score v y (P x y (before l.val x)) else 0

def unitCost (X Y : Type*) [Fintype X] [Fintype Y] : ℚ :=
  (Fintype.card (Orders X) : ℚ) * Fintype.card Y

omit [Fintype X] [DecidableEq X] [DecidableRel G] in
lemma basis_at (hv : General v) (hy : n+1 ≤ Fintype.card Y) (y : Y) :
    ∃ b : Basis (Fin (n+1)) ℚ (Vec n), b 0 = v y := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (n+1)) ≤ Fintype.card Y by simpa using hy)
  obtain ⟨b,hb⟩ := hv (f.trans (Equiv.swap (f 0) y).toEmbedding)
  exact ⟨b,by simpa using hb 0⟩

omit [Fintype X] in
lemma not_before (l : List X) (x : X) : x ∉ before l x := by
  induction l with
  | nil => simp [before]
  | cons y l ih =>
    by_cases he : y = x
    · subst y; simp
    · rw [before_other _ he]
      exact fun h => h.elim (Ne.symm he) ih

lemma cost_base (hv : General v) (hy : n+1 ≤ Fintype.card Y)
    (P : Test X Y 0) (base : ∀ x y U a, P x y U a) : cost G v P = 0 := by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  obtain ⟨b,e⟩ := basis_at v hv hy y
  rw [score_empty_tuple v _ _ (base _ _ _) b _ e,ite_self]

lemma cost_row (hv : General v) (hd : ∀ x, n+1 ≤ degree G x)
    (R : X → Set X → Family Y (1+p)) (Q : Test X Y p) (hn : 1+p ≤ n)
    (attach : ∀ x y U, x ∉ U → G x y → ∀ a, Q x y U a →
      R x U (Fin.append (fun _ : Fin 1 => y) a)) :
    cost G v (fun x _ => R x) ≤ cost G v Q := by
  unfold cost
  refine sum_le_sum fun l _ => sum_le_sum fun x _ => ?_
  rw [← sum_filter,← sum_filter]
  have hs := hd x
  unfold degree at hs
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hs
  exact score_row v hv _ hs _ _ hn (fun y hy =>
    attach x y _ (not_before _ _) (mem_filter.mp hy).2)

lemma cost_column (hv : General v) (hy : n+1 ≤ Fintype.card Y)
    (R : Y → Set X → Family Y p) (P : Test X Y p) (hn : p ≤ n)
    (mono : ∀ y, Monotone (R y))
    (attach : ∀ x y U, x ∉ U → G x y → ∀ a, P x y U a → R y (insert x U) a) :
    cost G v (fun _ => R) ≤ cost G v P + unitCost X Y := by
  unfold cost unitCost
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  have hc : (Fintype.card (Orders X) : ℚ) * Fintype.card Y =
      ∑ _ : Orders X, ∑ _ : Y, (1 : ℚ) := by simp
  rw [hc]
  apply sum_le_sum
  intro l _
  rw [sum_comm,sum_comm (s := univ (α := X)),← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  obtain ⟨b,e⟩ := basis_at v hv hy y
  have t := column_bound_one (fun U => score v y (R y U)) (fun x U => score v y (P x y U))
    (fun x => G x y) (fun _ _ h => score_anti v _ (mono y h))
    (fun U => score_nonneg v _ _ b 0 e) (score_le_one v _ _ hn)
    (fun x U hx h => score_anti v _ (attach x y U hx h)) l.val
    (l.property.nodup_iff.mpr (nodup_toList _))
  have et : l.val.toFinset = univ := by
    ext x
    rw [List.mem_toFinset,l.property.mem_iff]
    simp [allRows]
  rw [et] at t
  rw [← sum_sub_distrib]
  simpa only [ite_sub_ite, sub_self] using t

lemma cost_swap (P : Test X Y p) :
    cost G v P = ∑ x, ∑ y, if G x y then
      ∑ l : Orders X, score v y (P x y (before l.val x)) else 0 := by
  unfold cost
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : G x y <;> simp [h]

lemma cost_split (hv : General v) (hy : n+1 ≤ Fintype.card Y)
    (P : Test X Y p) (Q : Test X Y q) (R : Test X Y (p+q))
    (hp : ∀ x y, Monotone (P x y)) (hq : ∀ x y, Monotone (Q x y))
    (hr : ∀ x y, Monotone (R x y)) (hn : p+q ≤ n)
    (glue : ∀ x y, ∀ U V : Set X, Disjoint U V → ∀ a c, P x y U a → Q x y V c →
      Function.Injective (Fin.append a c) → R x y (U ∪ V) (Fin.append a c)) :
    cost G v R ≤ cost G v P + cost G v Q := by
  rw [cost_swap,cost_swap,cost_swap,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases h : G x y
  · simp only [h,ite_true]
    obtain ⟨b,e⟩ := basis_at v hv hy y
    exact score_split v _ (nodup_toList _) x (by simp) y b 0 e
      _ _ _ (hp x y) (hq x y) (hr x y) hn (glue x y)
  · simp [h]

lemma cost_present (P : Test X Y p) (hn : p ≤ n) (m : ℕ)
    (he : m * Fintype.card Y < pairs G) (bound : cost G v P ≤ m * unitCost X Y) :
    ∃ (l : Orders X) (x : X) (y : Y), G x y ∧ marked v y (P x y (before l.val x)) ≠ ⊥ := by
  by_contra! bad
  have one (l : Orders X) (x : X) (y : Y) (h : G x y) :
      score v y (P x y (before l.val x)) = 1 := by
    unfold score loss
    rw [bad l x y h,finrank_bot,Nat.cast_zero,sub_zero,
      div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne')]
  have cnt (l : Orders X) : (∑ x, ∑ y, if G x y then
      score v y (P x y (before l.val x)) else 0) = (pairs G : ℚ) := by
    unfold pairs
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : G x y
    · simp [h,one l x y h]
    · simp [h]
  unfold cost unitCost at bound
  simp_rw [cnt,sum_const,card_univ,nsmul_eq_mul] at bound
  let _ : Nonempty (Orders X) := ⟨⟨_,List.Perm.refl _⟩⟩
  rw [mul_left_comm] at bound
  have h := le_of_mul_le_mul_left bound (Nat.cast_pos.mpr Fintype.card_pos)
  exact he.not_ge (by exact_mod_cast h)

end Shore
