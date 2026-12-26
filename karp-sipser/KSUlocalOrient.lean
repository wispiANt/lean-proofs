module
public import KSUordWords
public import KSUcolor
@[expose] public section
noncomputable section
namespace ULocal
open KS KSRandom Finset
variable {V : Type} [LinearOrder V]
open scoped Classical

theorem ordered_sum (W : Finset V) (g : V → V → ℝ) (h : ∀ x, g x x = 0) :
    (∑ x ∈ W, ∑ y ∈ W, g x y) =
    ∑ e ∈ (W ×ˢ W).filter (fun e => e.1 < e.2), (g e.1 e.2 + g e.2 e.1) := by
  rw [sum_add_distrib,sum_filter,sum_filter,sum_product,sum_product]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with a|a|a
  · simp [a,not_lt_of_ge a.le]
  · subst y; simp [h]
  · simp [a,not_lt_of_ge a.le]

private def side (B C : Finset V) (f : V → Bool) (a : Bool) :=
  C.filter fun x => x ∉ B ∨ f x = a

private theorem chosen (W B C : Finset V) (un : W = B ∪ C) (eq : B.card = C.card)
    (f : V → Bool) : ∃ a, W.card ≤ 2*(side B C f a).card := by
  have u : side B C f true ∪ side B C f false = C := by
    ext x; cases h : f x <;> simp [side,h] <;> tauto
  have i : side B C f true ∩ side B C f false = C \ B := by
    ext x; cases h : f x <;> simp [side,h]; tauto
  have q := card_union_add_card_inter (side B C f true) (side B C f false)
  rw [u,i] at q
  have w : W.card = B.card + (C \ B).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right,un]
    congr 1
    ext x; simp
  by_cases t : W.card ≤ 2*(side B C f true).card
  · exact ⟨_,t⟩
  · exact ⟨false,by omega⟩

private def load (B C : Finset V) (x y : V) : ℝ :=
  (if x ∈ B then ind (y ∈ C) else ind (y ∈ B)) +
  (if x ∈ C then ind (y ∈ B) else ind (y ∈ C))

private theorem load_low (W D : Finset V) (sub : D ⊆ W) (E : V → V → Prop)
    (x : V) (h : highDeg D E x) :
    2 ≤ ∑ y ∈ W, ind (E x y)*ind (y ∈ D) := by
  obtain ⟨y,hy,z,hz,ne,e,g⟩ := h
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show ({y,z} : Finset V) ⊆ W from insert_subset (sub hy) (singleton_subset_iff.mpr (sub hz)))
    (fun i _ _ => mul_nonneg (ind_bounds _).1 (ind_bounds _).1))
  rw [sum_insert (by simp [ne]),sum_singleton]; norm_num [ind,e,g,hy,hz]

private theorem load_le (W B C : Finset V) (un : W = B ∪ C) (E : V → V → Prop)
    (x : V) (hx : x ∈ W) :
    4 * ind (x ∉ (B.filter (fun v => ¬ highDeg C E v) ∪ C.filter (fun v => ¬ highDeg B E v))) ≤
    ∑ y ∈ W, ind (E x y)*load B C x y := by
  rw [un,mem_union] at hx
  by_cases z : x ∉ (B.filter (fun v => ¬ highDeg C E v) ∪ C.filter (fun v => ¬ highDeg B E v))
  · rw [ind_yes z,mul_one]
    simp only [mem_union,mem_filter,not_or,not_and,not_not] at z
    have l (h : x ∈ B) := load_low W C (un ▸ subset_union_right) E x (z.1 h)
    have r (h : x ∈ C) := load_low W B (un ▸ subset_union_left) E x (z.2 h)
    by_cases t : x ∈ B <;> by_cases u : x ∈ C
    · simp only [load,t,u,ite_true,mul_add,sum_add_distrib]; linarith [l t,r u]
    · simp only [load,t,u,ite_true,ite_false,mul_add,sum_add_distrib]; linarith [l t]
    · simp only [load,t,u,ite_true,ite_false,mul_add,sum_add_distrib]; linarith [r u]
    · tauto
  · rw [ind_no z,mul_zero]
    apply sum_nonneg; intro y _
    apply mul_nonneg (ind_bounds _).1
    unfold load
    split_ifs <;> exact add_nonneg (ind_bounds _).1 (ind_bounds _).1

set_option maxHeartbeats 800000 in
private theorem per (B C : Finset V) (f : V → Bool) (a : Bool) (x y : V)
    (hx : x ∈ B ∨ x ∈ C) (hy : y ∈ B ∨ y ∈ C) :
    load B C x y + load B C y x + ind (x ∈ side B C f a ↔ y ∈ side B C f a) ≤
      4 + ind (f x = f y) := by
  have ax : ind (f x = a ↔ f y = a) = ind (f x = f y) := by
    cases a <;> cases f x <;> cases f y <;> simp
  have b := ind_bounds (f x = f y)
  have d := ind_bounds (f x = a)
  have d' := ind_bounds (f y = a)
  have e := ind_bounds (¬f x = a)
  have e' := ind_bounds (¬f y = a)
  have i : ind True = 1 := ind_yes trivial
  have j : ind False = 0 := ind_no id
  by_cases xb : x ∈ B <;> by_cases xc : x ∈ C <;> by_cases yb : y ∈ B <;>
    by_cases yc : y ∈ C <;> simp [xb,xc,yb,yc] at hx hy <;>
    simp [load,side,xb,xc,yb,yc,i,j,ax] <;> linarith

private theorem ind_card {A : Type} (T : Finset A) (P : A → Prop) [DecidablePred P] :
    (∑ x ∈ T, ind (P x)) = ((T.filter P).card:ℝ) := by
  rw [← sum_boole]; apply sum_congr rfl; intro x _; by_cases h : P x <;> simp [h,ind]

private theorem load_sum (W B C : Finset V) (E : V → V → Prop)
    (sym : rev E = E) (irr : ∀ i, ¬E i i) :
    (∑ x ∈ W, ∑ y ∈ W, ind (E x y)*load B C x y) =
    ∑ e ∈ inside W E, (load B C e.1 e.2 + load B C e.2 e.1) := by
  rw [ordered_sum W (fun x y => ind (E x y)*load B C x y)
    (by intro x; rw [ind_no (irr x),zero_mul])]
  unfold inside
  conv_rhs => rw [← filter_filter,sum_filter]
  apply sum_congr rfl
  intro e _
  have h : E e.2 e.1 = E e.1 e.2 := congrFun (congrFun sym e.1) e.2
  rw [h]; by_cases a : E e.1 e.2 <;> simp [a,ind]
open scoped Classical in
theorem assign {δ : ℝ} (_hd : 0 < δ) (E : V → V → Prop) (sym : rev E = E)
    (irr : ∀ i, ¬E i i) (W B C : Finset V) (un : W = B ∪ C) (eq : B.card = C.card)
    (degree : ((inside W E).card:ℝ) ≤ (1+δ)*W.card)
    (b : ((B.filter (fun v => ¬ highDeg C E v)).card:ℝ) ≤ δ*W.card)
    (c : ((C.filter (fun v => ¬ highDeg B E v)).card:ℝ) ≤ δ*W.card)
    (L : ℕ) (lp : 0 < L) (ls : 1 ≤ δ*L)
    (far : ∀ Y ⊆ W, Y.Nonempty → (∀ i ∈ W, ∀ j ∈ W, E i j → (i ∈ Y ↔ j ∈ Y)) → L ≤ Y.card) :
    ((W.filter (fun v => ¬ highDeg W E v)).card:ℝ) ≤ 2*δ*W.card ∧
    ∃ S ⊆ W, W.card ≤ 2*S.card ∧ S ⊆ C ∧ W \ S ⊆ B ∧
      (((inside W E).filter (fun e => e.1 ∈ S ↔ e.2 ∈ S)).card:ℝ) ≤ 100*δ*W.card
    := by
  let M := B.filter (fun v => ¬ highDeg C E v) ∪ C.filter (fun v => ¬ highDeg B E v)
  have small : (M.card:ℝ) ≤ 2*δ*W.card := by
    have h := card_union_le (B.filter (fun v => ¬ highDeg C E v)) (C.filter (fun v => ¬ highDeg B E v))
    have hc := (Nat.cast_le (α:=ℝ)).mpr h
    rw [Nat.cast_add] at hc; unfold M; linarith
  constructor
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) small
    intro x h
    have low := (mem_filter.mp h).2
    have no (D : Finset V) (sub : D ⊆ W) : ¬ highDeg D E x := by
      rintro ⟨y,hy,z,hz,m⟩
      exact low ⟨y,sub hy,z,sub hz,m⟩
    have hx := (mem_filter.mp h).1
    rw [un,mem_union] at hx
    exact mem_union.mpr (hx.imp (fun h => mem_filter.mpr ⟨h,no C (un ▸ subset_union_right)⟩)
      (fun h => mem_filter.mpr ⟨h,no B (un ▸ subset_union_left)⟩))
  obtain ⟨f,hf⟩ := U.color_bound E sym W L far
  obtain ⟨a,h⟩ := chosen W B C un eq f
  refine ⟨side B C f a,Subset.trans (filter_subset _ C) (un ▸ subset_union_right),
    h,filter_subset _ _,?_,?_⟩
  · intro x hx
    rw [mem_sdiff,un,mem_union] at hx
    simp [side] at hx; tauto
  have hf' : (L:ℝ)*((((inside W E).filter fun e => f e.1 = f e.2).card : ℝ)+ W.card)
      ≤ (L:ℝ)*(inside W E).card + W.card := by
    simp only [inside,filter_filter,and_assoc]; exact_mod_cast hf
  have m : (((inside W E).filter fun e => f e.1 = f e.2).card : ℝ) ≤ 2*δ*W.card := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<L by exact_mod_cast lp)
    nlinarith [mul_le_mul_of_nonneg_left degree (Nat.cast_nonneg (α:=ℝ) L),
      mul_le_mul_of_nonneg_right ls (Nat.cast_nonneg (α:=ℝ) W.card)]
  have lo := sum_le_sum fun x hx => load_le W B C un E x hx
  change (∑ x ∈ W, 4 * ind (x ∉ M)) ≤ _ at lo
  rw [← mul_sum,ind_card,load_sum W B C E sym irr] at lo
  have d : (W.card:ℝ) ≤ ((W.filter fun x => x ∉ M).card : ℝ) + M.card := by
    exact_mod_cast (show W.card ≤ (W.filter fun x => x ∉ M).card + M.card from
      le_trans (card_le_card (by intro x hx; simp [hx]; tauto)) (card_union_le _ _))
  have hi := sum_le_sum (s:=inside W E) fun e he => by
    have xy := mem_product.mp (mem_filter.mp he).1
    rw [un,mem_union,mem_union] at xy
    exact per B C f a e.1 e.2 xy.1 xy.2
  rw [sum_add_distrib,sum_add_distrib (g:=fun e : V × V => ind (f e.1 = f e.2)),ind_card,ind_card,
    sum_const,nsmul_eq_mul] at hi
  linarith
end ULocal
end
