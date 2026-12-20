module

public import Spectrum335
public import Forest335
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Classical Matrix
namespace Trees335

/-- The hubs cover every edge, and one private leaf per hub supplies a matching. -/
theorem build_positive_count {H E : Type} [Fintype H] [Fintype E] [DecidableEq H] [DecidableEq E]
    {direct : H → H → Prop} {ends : E → H × H} {leaves : H → ℕ}
    (hp : ∀ i, 0 < leaves i) (forest : (build direct ends leaves).IsAcyclic) :
    (positives (build direct ends leaves)).length = Fintype.card H := by
  let hub : H → Vert H E leaves := Sum.inl
  let leaf : H → Vert H E leaves := fun i => Sum.inr (.inr ⟨i,⟨0,hp i⟩⟩)
  have injectHub : Function.Injective hub := Sum.inl_injective
  have injectLeaf : Function.Injective leaf := by
    intro i j he
    exact congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj he))
  have cover : (build direct ends leaves).IsVertexCover (Set.range hub) := by
    rintro (i|x) (j|y) e
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
    · cases x <;> cases y <;> simp [build] at e
  have size : (Set.range hub).ncard = Fintype.card H := by
    rw [Set.ncard_range_of_injective injectHub, Nat.card_eq_fintype_card]
  let e := (Fintype.equivFin H).symm
  refine positive_count_of_matching_and_cover forest cover size (hub ∘ e) (leaf ∘ e)
    (injectHub.comp e.injective) (injectLeaf.comp e.injective) ?_ ?_
  · exact fun i j => by simp [hub,leaf]
  · intro i
    simp [hub,leaf,build]

theorem Odd.positive_count {s m : ℕ} (h : Odd.feasible s m)
    (ht : (Odd.graph s m).IsTree) :
    (positives (Odd.graph s m)).length = s+1 := by
  have hp : ∀ i, 0 < Odd.leaves s m i := h.2.2.2.2.2.2.2.2.2
  rw [show s + 1 = Fintype.card (Option (Fin s)) by simp]
  exact build_positive_count (H := Option (Fin s)) (E := Odd.Connector s m)
    (direct := fun i j => i = none ∧ ∃ r : Fin s, j = some r ∧ r.val < Odd.b s m)
    (ends := fun e => (none, some e.val)) hp ht.isAcyclic


/-- Squared distance for a list padded by zeroes. The target has s entries a,
one entry b (zero in the even case), then zeroes. -/
def sqLoss (P : List ℝ) (s : ℕ) (a b : ℝ) : ℝ :=
  (P.map (fun x => x^2)).sum + s*a^2 + b^2 -
    2 * (a * (P.take s).sum + b * P[s]?.getD 0)

theorem sqLoss_step (P : List ℝ) (s : ℕ) (a b : ℝ) :
    sqLoss P (s+1) a b = (P[0]?.getD 0 - a)^2 + sqLoss P.tail s a b := by
  cases P <;> simp [sqLoss] <;> ring

theorem sqLoss_end (P : List ℝ) (a b : ℝ) :
    sqLoss P 0 a b = (P[0]?.getD 0 - b)^2 + (P.tail.map (fun x => x^2)).sum := by
  cases P <;> simp [sqLoss] ; ring

theorem sqLoss_nonneg (P : List ℝ) (s : ℕ) (a b : ℝ) :
    0 ≤ sqLoss P s a b := by
  induction s generalizing P with
  | zero =>
    rw [sqLoss_end]
    refine add_nonneg (sq_nonneg _) (List.sum_nonneg ?_)
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _
  | succ s ih =>
    rw [sqLoss_step]
    exact add_nonneg (sq_nonneg _) (ih _)

theorem sqLoss_coord (P : List ℝ) (s : ℕ) (a b : ℝ) (i : ℕ) :
    (P[i]?.getD 0 - (if i < s then a else if i = s then b else 0))^2 ≤ sqLoss P s a b := by
  induction s generalizing P i with
  | zero =>
    rw [sqLoss_end]
    cases i with
    | zero =>
      simp only [lt_self_iff_false, ite_false, ite_true]
      apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact sq_nonneg _
    | succ i =>
      simp only [Nat.not_lt_zero, Nat.succ_ne_zero, ite_false, sub_zero]
      refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
      have eq : P[i+1]? = P.tail[i]? := by cases P <;> simp
      rw [eq]
      clear eq
      induction P.tail generalizing i with
      | nil => simp
      | cons x l ih =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.sum_cons]
          apply le_add_of_nonneg_right
          apply List.sum_nonneg
          intro z hz
          obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
          exact sq_nonneg _
        | succ i =>
          simp only [List.getElem?_cons_succ, List.map_cons, List.sum_cons]
          exact (ih i).trans (le_add_of_nonneg_left (sq_nonneg _))
  | succ s ih =>
    rw [sqLoss_step]
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ite_true]
      exact le_add_of_nonneg_right (sqLoss_nonneg _ _ _ _)
    | succ i =>
      have eq : P[i+1]? = P.tail[i]? := by cases P <;> simp
      simp only [eq, Nat.succ_lt_succ_iff, Nat.succ.injEq]
      exact (ih _ i).trans (le_add_of_nonneg_left (sq_nonneg _))

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem even_loss (ht : G.IsTree) (s : ℕ) (a : ℝ)
    (target : s*a^2 = ((Fintype.card V - 1 : ℕ) : ℝ)) :
    sqLoss (positives G) s a 0 =
      2 * ((Fintype.card V - 1 : ℕ) : ℝ) - a * ky (2*s) G := by
  rw [sqLoss, tree_squares ht, target, (ky_paired ht.isBipartite s).1]
  ring

theorem odd_loss (ht : G.IsTree) (s : ℕ) (b : ℝ)
    (target : (4*(s:ℝ)+1)*b^2 = ((Fintype.card V - 1 : ℕ) : ℝ)) :
    sqLoss (positives G) s (2*b) b =
      2 * ((Fintype.card V - 1 : ℕ) : ℝ) - 2*b * ky (2*s+1) G := by
  rw [sqLoss, tree_squares ht, ← target, (ky_paired ht.isBipartite s).2]
  ring

theorem filter_bound (P : List ℝ) (h : ℕ) (t : ℝ)
    (bound : ∀ i : ℕ, h ≤ i → P[i]?.getD 0 ≤ t) :
    ((P : Multiset ℝ).filter (t < ·)).card ≤ h := by
  induction P generalizing h with
  | nil => simp
  | cons x xs ih =>
    have tail : ∀ i : ℕ, h-1 ≤ i → xs[i]?.getD 0 ≤ t := by
      intro i hi
      simpa using bound (i+1) (by omega)
    have e := ih (h-1) tail
    rw [← Multiset.cons_coe]
    by_cases hx : t < x
    · have pos : 0 < h := by
        by_contra! hh
        exact hx.not_ge (by simpa using bound 0 hh)
      rw [Multiset.filter_cons_of_pos _ hx, Multiset.card_cons]
      exact (Nat.succ_le_succ e).trans (by omega)
    · rw [Multiset.filter_cons_of_neg _ hx]
      exact e.trans (Nat.sub_le _ _)

/-- Uniform tail exclusion. Use h=s, b=0 for even objectives, h=s+1 for odd. -/
theorem loss_excludes_large_tail (P : List ℝ) (s h : ℕ) (a b : ℝ)
    (arity : (h = s ∧ b = 0) ∨ h = s+1)
    (small : sqLoss P s a b ≤ (invBudget (h+1))⁻¹) :
    ((P : Multiset ℝ).filter (Real.sqrt (invBudget (h+1))⁻¹ < ·)).card ≤ h := by
  apply filter_bound
  intro i hi
  have d := (sqLoss_coord P s a b i).trans small
  have e : (if i < s then a else if i = s then b else 0) = 0 := by
    split_ifs <;> rcases arity with ⟨rfl,rfl⟩|rfl <;> first | rfl | omega
  rw [e, sub_zero] at d
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt d))

theorem length_of_small_loss (P : List ℝ) (s h : ℕ) (a b : ℝ)
    (arity : h = s ∨ (h = s+1 ∧ sqLoss P s a b < b^2))
    (small : sqLoss P s a b < a^2) : h ≤ P.length := by
  by_contra! short
  have bound := sqLoss_coord P s a b P.length
  rw [List.getElem?_eq_none (by omega), Option.getD_none, zero_sub, neg_sq] at bound
  split_ifs at bound <;> rcases arity with rfl|⟨rfl,hb⟩ <;> first | omega | linarith

theorem sqLoss_sum (P : List ℝ) (s : ℕ) (a b : ℝ) :
    sqLoss P s a b =
      (∑ i : Fin s, (P[i.val]?.getD 0 - a)^2) + (P[s]?.getD 0 - b)^2 +
      ((P.drop (s+1)).map (fun x => x^2)).sum := by
  induction s generalizing P with
  | zero => simp [sqLoss_end]
  | succ s ih =>
    rw [sqLoss_step, ih, Fin.sum_univ_succ]
    cases P <;> simp [Fin.val_succ] <;> ring

theorem sqLoss_of_length (P : List ℝ) (s : ℕ) (a b : ℝ) (h : P.length ≤ s+1) :
    sqLoss P s a b =
      (∑ i : Fin s, (P[i.val]?.getD 0 - a)^2) + (P[s]?.getD 0 - b)^2 := by
  rw [sqLoss_sum, List.drop_eq_nil_of_le h]
  simp

theorem small_gram (c : G.Coloring (Fin 2)) (s h : ℕ) (a b : ℝ)
    (arity : (h = s ∧ b = 0) ∨ h = s+1)
    (small : sqLoss (positives G) s a b ≤ (invBudget (h+1))⁻¹) :
    let p := fun i => c i = 0
    let B := (adj G).submatrix (fun i : {i // p i} => i.val)
      (fun j : {i // ¬p i} => j.val)
    ¬negDim ((invBudget (h+1))⁻¹ • (1 : Matrix {i // ¬p i} {i // ¬p i} ℝ) - Bᵀ * B)
      (h+1) := by
  intro p B hn
  exact (Nat.not_succ_le_self h) (((positive_threshold c
    (inv_nonneg.mpr (invBudget_pos (h+1)).le) (h+1)).mp hn).trans
      (loss_excludes_large_tail _ _ _ _ _ arity small))

theorem tree_entry_le_mass (tree : G.IsTree) (i : ℕ) :
    ((positives G)[i]?.getD 0)^2 ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have h := sqLoss_coord (positives G) 0 0 0 i
  simpa [sqLoss, tree_squares tree] using h

/-- The error on each squared eigenvalue is uniformly bounded once the
distance budget is O(1/m), including for repeated roots. -/
theorem squared_offsets (tree : G.IsTree) {s : ℕ} {a b C : ℝ}
    (target : s*a^2 + b^2 = ((Fintype.card V - 1 : ℕ) : ℝ))
    (small : ((Fintype.card V - 1 : ℕ) : ℝ) * sqLoss (positives G) s a b ≤ C)
    (i : ℕ) :
    let y := if i < s then a else if i = s then b else 0
    |((positives G)[i]?.getD 0)^2 - y^2| ≤ 2 * Real.sqrt C := by
  intro y
  let m : ℝ := ((Fintype.card V - 1 : ℕ) : ℝ)
  let x := (positives G)[i]?.getD 0
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hy : y^2 ≤ m := by
    unfold y
    split_ifs with hi
    · have hs : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      change _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ)
      rw [← target]
      exact (le_mul_of_one_le_left (sq_nonneg _) hs).trans (le_add_of_nonneg_right (sq_nonneg _))
    · change _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ)
      rw [← target]
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · simpa using hm
  have hx : x^2 ≤ m := tree_entry_le_mass tree i
  have d : (x-y)^2 ≤ sqLoss (positives G) s a b := sqLoss_coord _ _ _ _ i
  have e : (x+y)^2 ≤ 4*m := by nlinarith [sq_nonneg (x-y)]
  have sq_le : (x^2-y^2)^2 ≤ 4*C := calc
    _ = (x+y)^2 * (x-y)^2 := by ring
    _ ≤ (4*m) * sqLoss (positives G) s a b := mul_le_mul e d (sq_nonneg _) (by linarith)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left small (by norm_num)
  have r := Real.sqrt_le_sqrt sq_le
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at r
  exact r

/-- The uniform threshold plus the distance estimate forces both the cover
number and the positive eigenvalue count. The matched indices witness rank. -/
theorem rigidity_of_small_loss (tree : G.IsTree) (s h : ℕ) (a b : ℝ)
    (arity : (h = s ∧ b = 0) ∨ (h = s+1 ∧ sqLoss (positives G) s a b < b^2))
    (small : sqLoss (positives G) s a b ≤ (invBudget (h+1))⁻¹)
    (high : sqLoss (positives G) s a b < a^2) :
    (positives G).length = h ∧
    (∃ C : Set V, G.IsVertexCover C ∧ C.ncard = h) ∧
    (∃ r c : Fin h → V, Function.Injective r ∧ Function.Injective c ∧
      (∀ i j, r i ≠ c j) ∧ ∀ i, G.Adj (r i) (c i)) := by
  obtain ⟨L,R,part⟩ := tree.isBipartite.exists_isBipartiteWith
  obtain ⟨C,hC,r,c,hr,hc,m⟩ := indexed_matching_cover part
  let x (i : Fin C.ncard) : V := r i
  let y (i : Fin C.ncard) : V := c i
  have ix : Function.Injective x := Subtype.val_injective.comp hr
  have iy : Function.Injective y := Subtype.val_injective.comp hc
  have sep (i j) : x i ≠ y j := part.disjoint.ne_of_mem (r i).property (c j).property
  have upper : C.ncard ≤ h := by
    by_contra! big
    let cast := Fin.castLE (show h + 1 ≤ C.ncard from big)
    have inj : Function.Injective cast := Fin.castLE_injective _
    have witness := matching_positive_threshold tree.isAcyclic (x ∘ cast) (y ∘ cast)
      (ix.comp inj) (iy.comp inj) (fun i j => sep _ _) (fun i => m _)
    have bound := loss_excludes_large_tail (positives G) s h a b
      (arity.imp_right And.left) small
    exact (Nat.not_succ_le_self h) (witness.trans bound)
  have lower := length_of_small_loss (positives G) s h a b (arity.imp_left And.left) high
  have count := positive_count_le_cover hC
  have size := le_antisymm upper (lower.trans count)
  refine ⟨le_antisymm (count.trans upper) lower, ⟨C,hC,size⟩, ?_⟩
  subst h
  exact ⟨x,y,ix,iy,sep,m⟩

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

/-- Ky ordering reverses the squared loss ordering for even k, allowing a
comparison tree on any type of the same cardinality. -/
theorem even_transfer (gt : G.IsTree) (ht : H.IsTree)
    (size : Fintype.card V = Fintype.card W) {s : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (win : ky (2*s) H ≤ ky (2*s) G) :
    sqLoss (positives G) s a 0 ≤ sqLoss (positives H) s a 0 := by
  rw [(ky_paired ht.isBipartite s).1, (ky_paired gt.isBipartite s).1] at win
  rw [sqLoss, sqLoss, tree_squares gt, tree_squares ht, size]
  linarith only [mul_le_mul_of_nonneg_left win ha]

theorem odd_transfer (gt : G.IsTree) (ht : H.IsTree)
    (size : Fintype.card V = Fintype.card W) {s : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (win : ky (2*s+1) H ≤ ky (2*s+1) G) :
    sqLoss (positives G) s (2*b) b ≤ sqLoss (positives H) s (2*b) b := by
  rw [(ky_paired ht.isBipartite s).2, (ky_paired gt.isBipartite s).2] at win
  rw [sqLoss, sqLoss, tree_squares gt, tree_squares ht, size]
  linarith only [mul_le_mul_of_nonneg_left win hb]

theorem even_repack (P : List ℝ) (s : ℕ) (a : ℝ) :
    sqLoss P (s+1) a 0 = sqLoss P s a a := by
  induction s generalizing P with
  | zero =>
    rw [sqLoss_step, sqLoss_end P a a]
    simp [sqLoss]
  | succ s ih =>
    rw [sqLoss_step, sqLoss_step P s a a, ih]
end Trees335
