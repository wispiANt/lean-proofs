module
public import Biclique.Permutation
@[expose] public section
namespace Biclique.Permutation
open Finset Equiv
open scoped Classical

variable {A B I K : Type}
noncomputable def pin (W : Finset (A ≃ B)) (s : Finset A) (f : A → B) :=
  W.filter fun p => ∀ x ∈ s, p x = f x

@[simp] theorem mem_pin {W : Finset (A ≃ B)} {s : Finset A} {f : A → B} {p : A ≃ B} :
    p ∈ pin W s f ↔ p ∈ W ∧ ∀ x ∈ s, p x = f x := by simp [pin]

/-- Swapping two admissible labels in one slot preserves admissibility. -/
def Closed (W : Finset (A ≃ B)) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, ∀ x, p.trans (swap (p x) (q x)) ∈ W

/-- Labeled slots and groups may have different underlying types. -/
noncomputable def typed [Fintype (A ≃ B)] (a : A → K) (b : B → K) :=
  univ.filter fun p : A ≃ B => ∀ x, b (p x) = a x

theorem typed_closed [Fintype (A ≃ B)] (a : A → K) (b : B → K) :
    Closed (typed a b) := by
  simp only [Closed, typed, mem_filter, mem_univ, true_and, trans_apply]
  intro p hp q hq x y
  by_cases e : p y = p x
  · rw [e, swap_apply_left, hq, ← hp x, ← e, hp]
  by_cases d : p y = q x
  · rw [d, swap_apply_right, hp, ← hq x, ← d, hp]
  rw [swap_apply_of_ne_of_ne e d, hp]

variable {W : Finset (A ≃ B)}
def AtSlot (W : Finset (A ≃ B)) (x : A) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, p.trans (swap (p x) (q x)) ∈ W

theorem AtSlot.pin_closed {x : A} (hw : AtSlot W x) (s : Finset A) (f : A → B) :
    AtSlot (pin W s f) x := by
  intro p hp q hq
  obtain ⟨h₁,h₂⟩ := mem_pin.mp hp
  obtain ⟨h₃,h₄⟩ := mem_pin.mp hq
  refine mem_pin.mpr ⟨hw p h₁ q h₃, fun y hy => ?_⟩
  rw [trans_apply]
  by_cases d : y = x
  · subst y; rw [swap_apply_left, h₄ x hy]
  have e : p y ≠ q x := by rw [h₂ y hy, ← h₄ y hy]; exact q.injective.ne d
  rw [swap_apply_of_ne_of_ne (p.injective.ne d) e, h₂ y hy]

theorem Closed.pin_closed (hw : Closed W) (s : Finset A) (f : A → B) :
    Closed (pin W s f) :=
  fun p hp q hq x => AtSlot.pin_closed (x := x)
    (fun r hr t ht => hw r hr t ht x) s f p hp q hq

noncomputable def force (x : A) (b : B) (p : A ≃ B) :=
  p.trans (swap (p x) b)

@[simp] theorem forced (x : A) (b : B) (p : A ≃ B) : force x b p x = b := by
  simp [force]

@[simp] theorem undo (x : A) (b : B) (p : A ≃ B) :
    force x (p x) (force x b p) = p := by
  unfold force
  simp only [trans_apply, swap_apply_left]
  rw [swap_comm b (p x)]
  ext y
  simp

/-- One forcing step has equally many preimages for every fixed permutation.
If a forbidden union persists under forcing, avoidance can only decrease. -/
theorem step (x : A) (hw : AtSlot W x) (b : B) (D : Finset (A ≃ B))
    (keep : ∀ p ∈ W, p ∈ D → force x b p ∈ D) :
    let V := W.filter fun p => p x = b
    (V \ D).card * W.card ≤ (W \ D).card * V.card := by
  intro V
  by_cases hv : V.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hv]
  obtain ⟨q,hq⟩ := hv
  obtain ⟨hq, eq⟩ := mem_filter.mp hq
  let R := W.image fun p => p x
  have back : ((V \ D) ×ˢ R).card ≤ (W \ D).card := by
    refine card_le_card_of_injOn (fun z => force x z.2 z.1) ?_ ?_
    · rintro ⟨p,c⟩ h
      obtain ⟨hp,hc⟩ := mem_product.mp h
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
      have h' : force x (r x) p ∈ W := hw p hp r hr
      refine mem_sdiff.mpr ⟨h', fun hd => hn ?_⟩
      have h'' := keep _ h' hd
      rwa [← e, undo] at h''
    · rintro ⟨p,c⟩ hp ⟨r,d⟩ hr h
      have ep := (mem_filter.mp (mem_sdiff.mp (mem_product.mp hp).1).1).2
      have er := (mem_filter.mp (mem_sdiff.mp (mem_product.mp hr).1).1).2
      change force x c p = force x d r at h
      have ht := congrArg (force x b) h
      rw [← ep, undo, ep, ← er, undo] at ht
      have hd := congrArg (fun u : A ≃ B => u x) h
      simp only [forced] at hd
      exact Prod.ext ht hd
  have forth : W.card ≤ (V ×ˢ R).card := by
    refine card_le_card_of_injOn (fun p => (force x b p, p x)) ?_ ?_
    · intro p hp
      refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,forced _ _ _⟩,mem_image_of_mem _ hp⟩
      rw [← eq]; exact hw p hp q hq
    · intro p hp r hr h
      simpa using congrArg (fun z : (A ≃ B) × B => force x z.2 z.1) h
  rw [card_product] at back forth
  exact (Nat.mul_le_mul_left _ forth).trans (by
    rw [mul_comm V.card, ← mul_assoc]; exact Nat.mul_le_mul_right _ back)

/-- Force the whole ordered menu, one slot at a time. The estimate also holds
for impossible menus and zero-probability conditioning events. -/
theorem conditioning (s : Finset A) (hw : ∀ x ∈ s, AtSlot W x) (f : A → B) (D : Finset (A ≃ B))
    (keep : ∀ x ∈ s, ∀ p ∈ W, p ∈ D → force x (f x) p ∈ D) :
    (pin W s f \ D).card * W.card ≤ (W \ D).card * (pin W s f).card := by
  induction s using Finset.induction_on with
  | empty => simp [pin]
  | @insert x s hx ih =>
    let U := pin W s f
    let V := pin W (insert x s) f
    have eq : V = U.filter fun p => p x = f x := by
      ext p
      simp [V,U,and_left_comm,and_comm]
    have a : (V \ D).card * U.card ≤ (U \ D).card * V.card := by
      rw [eq]
      exact step x ((hw x (mem_insert_self _ _)).pin_closed s f) (f x) D fun p hp =>
        keep x (mem_insert_self _ _) p (mem_pin.mp hp).1
    have b := ih (fun y hy => hw y (mem_insert_of_mem hy)) fun y hy => keep y (mem_insert_of_mem hy)
    by_cases hu : U.Nonempty
    · apply (mul_le_mul_iff_left₀ (card_pos.mpr hu)).mp
      change (V \ D).card * W.card * U.card ≤ (W \ D).card * V.card * U.card
      calc
        _ = (V \ D).card * U.card * W.card := by ring
        _ ≤ (U \ D).card * V.card * W.card := Nat.mul_le_mul_right _ a
        _ = (U \ D).card * W.card * V.card := by ring
        _ ≤ (W \ D).card * U.card * V.card := Nat.mul_le_mul_right _ b
        _ = _ := by ring
    · change (V \ D).card * W.card ≤ (W \ D).card * V.card
      simp [eq,not_nonempty_iff_eq_empty.mp hu]

/-- A pair of ordered menus conflict for the local lemma when they have
a slot or a label in common. -/
def near (s : I → Finset A) (f : I → A → B) (i j : I) : Prop :=
  (∃ x ∈ s i, x ∈ s j) ∨ (∃ x ∈ s i, ∃ y ∈ s j, f i x = f j y)

theorem menu_bound (hw : Closed W) (s : I → Finset A) (f : I → A → B)
    (i : I) (T : Finset I) (h : ∀ j ∈ T, ¬ near s f i j) :
    let E := fun j => pin W (s j) (f j)
    (E i ∩ avoid W E T).card * W.card ≤ (avoid W E T).card * (E i).card := by
  intro E
  by_cases he : (E i).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨q,hq⟩ := he
  obtain ⟨hq,hf⟩ := mem_pin.mp hq
  have eq : E i ∩ avoid W E T = E i \ T.biUnion E := by
    ext p
    simp only [avoid, mem_inter, mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,(mem_pin.mp a.1).1,a.2⟩⟩
  rw [eq]
  apply conditioning _ (fun x _ p hp q hq => hw p hp q hq x)
  intro x hx p hp hd
  obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hd
  refine mem_biUnion.mpr ⟨j,hj,mem_pin.mpr ⟨?_,?_⟩⟩
  · rw [← hf x hx]; exact hw p hp q hq x
  · intro y hy
    have e : y ≠ x := fun a => h j hj (.inl ⟨x,hx,a ▸ hy⟩)
    have d := (mem_pin.mp hp').2 y hy
    have v : p y ≠ f i x := fun a => h j hj (.inr ⟨x,hx,y,hy,a.symm.trans d⟩)
    exact (swap_apply_of_ne_of_ne (p.injective.ne e) v).trans d

/-- Ordered-menu avoidance for arbitrary finite typed permutation spaces,
allowing upper bounds on event probabilities. -/
theorem menu_avoidance (hw : Closed W) (hne : W.Nonempty)
    (s : I → Finset A) (f : I → A → B) (p : I → ℝ)
    (bound : ∀ i, ((pin W (s i) (f i)).card : ℝ) ≤ p i * W.card)
    (small : ∀ i, 2*p i < 1)
    (budget : ∀ i (U : Finset I), (∀ j ∈ U, near s f i j) → ∑ j ∈ U, p j ≤ 1/4)
    (S : Finset I) :
    ∃ q ∈ W, ∀ i ∈ S, ∃ x ∈ s i, q x ≠ f i x := by
  let E := fun i => pin W (s i) (f i)
  have w : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr hne
  have pos (i : I) : 0 ≤ p i := by
    apply (mul_le_mul_iff_left₀ w).mp
    rw [zero_mul]
    exact (Nat.cast_nonneg _).trans (bound i)
  have lop (i : I) (T : Finset I) (_ : i ∉ T) (h : ∀ j ∈ T, ¬ near s f i j) :
      ((E i ∩ avoid W E T).card : ℝ) ≤ p i * (avoid W E T).card := by
    apply (mul_le_mul_iff_left₀ w).mp
    have l := Nat.cast_le (α := ℝ) |>.mpr (menu_bound hw s f i T h)
    rw [Nat.cast_mul,Nat.cast_mul] at l
    refine l.trans ?_
    rw [mul_comm (p i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg _)
  obtain ⟨q,hq⟩ := lopsided W E (near s f) p hne pos small lop budget S
  obtain ⟨hq,ha⟩ := mem_avoid.mp hq
  refine ⟨q,hq,fun i hi => ?_⟩
  by_contra! g
  exact ha i hi (mem_pin.mpr ⟨hq,g⟩)

/-- Board and group loads imply the neighborhood budget. A shared slot
must belong to the same board, and a shared group can be charged to any
slot of the first menu requiring that group. -/
theorem load_bound {V : Type} (s : I → Finset A) (f : I → A → B)
    (board : I → V) (p : I → ℝ) (δ : ℝ)
    (pos : ∀ i, 0 ≤ p i)
    (same : ∀ i j, ∀ x ∈ s i, x ∈ s j → board i = board j)
    (boards : ∀ v (U : Finset I), (∀ j ∈ U, board j = v) → ∑ j ∈ U, p j ≤ δ)
    (groups : ∀ b (U : Finset I), (∀ j ∈ U, ∃ y ∈ s j, f j y = b) → ∑ j ∈ U, p j ≤ δ)
    (i : I) (U : Finset I) (h : ∀ j ∈ U, near s f i j) :
    ∑ j ∈ U, p j ≤ ((s i).card + 1 : ℝ) * δ := by
  let b := U.filter fun j => board j = board i
  let g := fun x => U.filter fun j => ∃ y ∈ s j, f j y = f i x
  have union (X Y : Finset I) : ∑ j ∈ X ∪ Y, p j ≤ (∑ j ∈ X, p j) + ∑ j ∈ Y, p j := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => pos j)
  have many (X : Finset A) : ∑ j ∈ X.biUnion g, p j ≤ ∑ x ∈ X, ∑ j ∈ g x, p j := by
    induction X using Finset.induction_on with
    | empty => simp
    | @insert x X hx ih =>
      rw [biUnion_insert,sum_insert hx]
      exact (union _ _).trans (add_le_add le_rfl ih)
  have hb := boards (board i) b fun j hj => (mem_filter.mp hj).2
  have hg (x : A) := groups (f i x) (g x) fun j hj => (mem_filter.mp hj).2
  have sub : U ⊆ b ∪ (s i).biUnion g := by
    intro j hj
    rcases h j hj with ⟨x,hx,hy⟩ | ⟨x,hx,y,hy,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,(same i j x hx hy).symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hj,y,hy,e.symm⟩⟩)
  calc
    _ ≤ ∑ j ∈ b ∪ (s i).biUnion g, p j :=
      sum_le_sum_of_subset_of_nonneg sub fun j _ _ => pos j
    _ ≤ (∑ j ∈ b, p j) + ∑ j ∈ (s i).biUnion g, p j :=
      union _ _
    _ ≤ δ + ∑ x ∈ s i, ∑ j ∈ g x, p j :=
      add_le_add hb (many _)
    _ ≤ δ + ∑ _x ∈ s i, δ := by
      exact add_le_add le_rfl (sum_le_sum fun x _ => hg x)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring


section Sampling
noncomputable def hit (W : Finset (A ≃ B)) (H : Finset A) (g : B) :=
  W.filter fun p => p.symm g ∈ H

/-- The sample space may itself be conditioned on containing a chosen
group. We need swap invariance only among the other groups. -/
def Symmetric (W : Finset (A ≃ B)) (R : Finset B) : Prop :=
  ∀ p ∈ W, ∀ g ∈ R, ∀ h ∈ R, p.trans (swap g h) ∈ W

variable {R : Finset B}
theorem symmetric_typed [Fintype (A ≃ B)] (a : A → K) (b : B → K)
    (same : ∀ g ∈ R, ∀ h ∈ R, b g = b h) :
    Symmetric (typed a b) R := by
  intro p hp g hg h hh
  have e := same g hg h hh
  have t := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩
  rw [trans_apply,← t x]
  by_cases eq : p x = g
  · rw [eq,swap_apply_left,e]
  by_cases eq' : p x = h
  · rw [eq',swap_apply_right,e]
  rw [swap_apply_of_ne_of_ne eq eq']

theorem Symmetric.hit_erase (hw : Symmetric W R) (H : Finset A) (g : B) :
    Symmetric (hit W H g) (R.erase g) := by
  intro p hp x hx y hy
  obtain ⟨hx,hxr⟩ := mem_erase.mp hx
  obtain ⟨hy,hyr⟩ := mem_erase.mp hy
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hw p hp x hxr y hyr,?_⟩
  simpa [swap_apply_of_ne_of_ne hx.symm hy.symm] using he

/-- Exact double count of the marginal, including sampling without
replacement on conditioning spaces. -/
theorem marginal (hw : Symmetric W R) (H : Finset A) (g : B) (hg : g ∈ R) :
    R.card * (hit W H g).card =
      ∑ p ∈ W, (R.filter fun h => p.symm h ∈ H).card := by
  have e (h : B) (hh : h ∈ R) : (hit W H g).card = (hit W H h).card := by
    refine card_bij (fun p _ => p.trans (swap g h)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hw p hp g hg h hh,by simpa using he⟩
    · intro p hp q hq eq
      ext x
      exact (swap g h).injective (congrArg (fun u : A ≃ B => u x) eq)
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      refine ⟨p.trans (swap g h),mem_filter.mpr ⟨hw p hp g hg h hh,by simpa using he⟩,?_⟩
      ext x
      simp
  calc
    _ = ∑ _h ∈ R, (hit W H g).card := by simp
    _ = ∑ h ∈ R, (hit W H h).card := sum_congr rfl e
    _ = _ := by simp only [hit,card_filter]; exact sum_comm

theorem hit_upper (hw : Symmetric W R) (H : Finset A) (g : B) (hg : g ∈ R)
    {r d : ℕ} (size : r * H.card ≤ d * R.card) :
    r * (hit W H g).card ≤ d * W.card := by
  have m := marginal hw H g hg
  have b : R.card * (hit W H g).card ≤ W.card * H.card := by
    rw [m]
    simpa using (sum_le_sum (s := W) (g := fun _ => H.card)
      (f := fun p => (R.filter fun h => p.symm h ∈ H).card)
      fun p _ => card_le_card_of_injOn p.symm
        (fun _ h => (mem_filter.mp h).2) p.symm.injective.injOn)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ⟨g,hg⟩)
  linarith only [Nat.mul_le_mul_left r b,Nat.mul_le_mul_right W.card size]

theorem hit_lower (hw : Symmetric W R) (H : Finset A) (g : B) (hg : g ∈ R)
    {r : ℕ} (size : ∀ p ∈ W, R.card ≤ r * (R.filter fun h => p.symm h ∈ H).card) :
    W.card ≤ r * (hit W H g).card := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ⟨g,hg⟩)
  calc
    _ = ∑ _p ∈ W, R.card := by simp
    _ ≤ ∑ p ∈ W, r * (R.filter fun h => p.symm h ∈ H).card := sum_le_sum size
    _ = _ := by rw [← mul_sum,← marginal hw H g hg]; ring
end Sampling

/-- Union bound for an arbitrary set of groups already allocated. -/
theorem touch (H : Finset A) (U : Finset B) {r d : ℕ}
    (upper : ∀ g ∈ U, r * (hit W H g).card ≤ d * W.card) :
    r * (U.biUnion (hit W H)).card ≤ d * U.card * W.card := by
  calc
    _ ≤ r * ∑ g ∈ U, (hit W H g).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ g ∈ U, r * (hit W H g).card := mul_sum _ _ _
    _ ≤ ∑ _g ∈ U, d * W.card := sum_le_sum upper
    _ = _ := by simp only [sum_const, smul_eq_mul]; ring

theorem choose_menu (H : Finset A) (U : Finset B) (D : Finset (A ≃ B)) {r d : ℕ}
    (upper : ∀ g ∈ U, r * (hit W H g).card ≤ d * W.card)
    (slack : r * D.card + d * U.card * W.card < r * W.card) :
    ∃ p ∈ W, p ∉ D ∧ Disjoint (H.image p) U := by
  have c : (D ∪ U.biUnion (hit W H)).card < W.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left r (card_union_le _ _)) ?_
    rw [mul_add]
    exact lt_of_le_of_lt (Nat.add_le_add_left (touch H U upper) _) slack
  obtain ⟨p,hp,h⟩ := exists_mem_notMem_of_card_lt_card c
  refine ⟨p,hp,fun hd => h (mem_union_left _ hd),disjoint_left.mpr ?_⟩
  intro g hg gu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  exact h (mem_union_right _ (mem_biUnion.mpr ⟨_,gu,mem_filter.mpr ⟨hp,by simpa⟩⟩))

variable {V : Type}
/-- Finite greedy allocation on a common uniform permutation space. The
pool R g is the type of g. The parameter t represents 1000s. -/
theorem allocate (M fresh : Finset V) (L : Finset B) (H : V → Finset A)
    (D : V → Finset (A ≃ B)) (R : B → Finset B) {r C t : ℕ}
    (width : ∀ v, (H v).card ≤ C)
    (many : M.card + L.card ≤ fresh.card)
    (pool : ∀ g, g ∈ R g) (symm : ∀ g, Symmetric W (R g))
    (size : ∀ g, r*C ≤ 8*(R g).card)
    (large : ∀ g, 2 ≤ (R g).card)
    (quota : ∀ v ∈ fresh, ∀ g ∈ L, ∀ p ∈ W,
      (R g).card ≤ 2*r*((R g).filter fun h => p.symm h ∈ H v).card)
    (tpos : 0 < t)
    (scale : 32*t*((M.card+L.card)*C) < r)
    (possible : ∀ v ∈ M, (D v).card < W.card)
    (one : ∀ v ∈ M, ∀ w ∈ M, t*W.card < t*(D v).card + W.card →
      t*W.card < t*(D w).card + W.card → v = w)
    (low : ∀ v ∈ fresh, 4*r*(D v).card < W.card) :
    ∃ T U, Placed (fun v m => ∃ p ∈ W, p ∉ D v ∧ (H v).image p = m) T U ∧
      M ⊆ T ∧ T ⊆ M ∪ fresh ∧ L ⊆ U ∧ T.card ≤ M.card+L.card := by
  refine greedy (C := C) M L fresh ?_ many (fun v => t*W.card < t*(D v).card + W.card) one ?_ ?_ ?_
  · rintro v _ ⟨p,_,_,rfl⟩
    exact card_image_le.trans (width v)
  · intro v hv _
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card (possible v hv)
    exact ⟨_,p,hp,hn,rfl⟩
  · intro v hv he U hu
    have upper (g : B) (_ : g ∈ U) : r*(hit W (H v) g).card ≤ 8*W.card :=
      hit_upper (symm g) _ _ (pool g) ((Nat.mul_le_mul_left r (width v)).trans (size g))
    have slack : r*(D v).card + 8*U.card * W.card < r*W.card := by
      have hw : 0 < W.card := (Nat.zero_le _).trans_lt (possible v hv)
      have z : t*(8*U.card) < r := by
        linarith only [scale, Nat.mul_le_mul_left (32*t) hu, Nat.zero_le (t*U.card)]
      apply Nat.lt_of_mul_lt_mul_left (a := t)
      linarith only [Nat.mul_lt_mul_of_pos_right z hw,Nat.mul_le_mul_left r (not_lt.mp he)]
    obtain ⟨p,hp,hn,hd⟩ := choose_menu _ _ _ upper slack
    exact ⟨_,⟨p,hp,hn,rfl⟩,hd⟩
  · intro v hv g hg U hu gu
    let Z := hit W (H v) g
    have l : W.card ≤ 2*r*Z.card := hit_lower (symm g) _ _ (pool g) (quota v hv g hg)
    have upper (b : B) (hb : b ∈ U) : r*(hit Z (H v) b).card ≤ 16*Z.card := by
      have bg : b ≠ g := fun e => gu (e ▸ hb)
      apply hit_upper ((symm b).hit_erase (H v) g) _ _ (mem_erase.mpr ⟨bg,pool b⟩)
      apply (Nat.mul_le_mul_left r (width v)).trans
      have e' : (R b).card ≤ ((R b).erase g).card + 1 := by
        by_cases z : g ∈ R b
        · exact (card_erase_add_one z).symm.le
        · simp [erase_eq_of_notMem z]
      have := large b
      have := size b
      omega
    have slack : r*(D v).card + 16*U.card * Z.card < r*Z.card := by
      have z : 32*U.card < r := by
        linarith only [scale,hu,Nat.mul_le_mul_right ((M.card+L.card)*C) tpos]
      linarith only [low v hv,l,Nat.mul_le_mul_right Z.card z.le]
    obtain ⟨p,hp,hn,hd⟩ := choose_menu _ _ _ upper slack
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    exact ⟨_,⟨p,hp,hn,rfl⟩,hd,mem_image.mpr ⟨_,hg,p.apply_symm_apply _⟩⟩

/-- The safe space excludes the groups used in the preliminary allocation
from the slots of the current board. -/
noncomputable def safe (W : Finset (A ≃ B)) (H : Finset A) (U : Finset B) :=
  W.filter fun p => ∀ x ∈ H, p x ∉ U

theorem safe_size (H : Finset A) (U : Finset B) {r d : ℕ} (hr : 0 < r)
    (upper : ∀ g ∈ U, r * (hit W H g).card ≤ d * W.card)
    (small : 2*d*U.card ≤ r) : W.card ≤ 2 * (safe W H U).card := by
  have sub : W ⊆ safe W H U ∪ U.biUnion (hit W H) := by
    intro p hp
    by_cases h : ∀ x ∈ H, p x ∉ U
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    push Not at h
    obtain ⟨x,hx,e⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,e,mem_filter.mpr ⟨hp,by simpa⟩⟩)
  apply Nat.le_of_mul_le_mul_left _ hr
  linarith only [Nat.mul_le_mul_left r ((card_le_card sub).trans (card_union_le _ _)),
    touch H U upper, Nat.mul_le_mul_right W.card small]

/-- Conditioning on assigned slots costs at most a factor of two for each
remaining ordered menu if at least half of the original space is safe. -/
theorem residual (hw : Closed W) (S H : Finset A) (a f : A → B)
    (dis : Disjoint S H)
    (half : W.card ≤ 2 * (safe W H (S.image a)).card) :
    (pin (pin W S a) H f).card * W.card ≤
      2 * (pin W H f).card * (pin W S a).card := by
  let U := S.image a
  let Z := safe W H U
  let P := pin W S a
  have sub : P ⊆ Z := by
    intro p hp
    obtain ⟨hp,e⟩ := mem_pin.mp hp
    refine mem_filter.mpr ⟨hp,fun x hx h => ?_⟩
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    exact disjoint_left.mp dis hy ((p.injective ((e y hy).trans eq)).symm ▸ hx)
  have cl (x : A) (hx : x ∈ H) : AtSlot Z x := by
    intro p hp q hq
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hw p hp q hq x, fun y hy => ?_⟩
    rw [trans_apply]
    by_cases e : p y = p x
    · rw [e,swap_apply_left]; exact eq x hx
    by_cases d : p y = q x
    · rw [d,swap_apply_right]; exact ep x hx
    rw [swap_apply_of_ne_of_ne e d]; exact ep y hy
  by_cases he : (pin Z H f).Nonempty
  case neg =>
    have e : pin P H f ⊆ pin Z H f := fun _ h =>
      mem_pin.mpr ⟨sub (mem_pin.mp h).1,(mem_pin.mp h).2⟩
    have eq := not_nonempty_iff_eq_empty.mp (fun h => he (h.mono e) : ¬(pin P H f).Nonempty)
    change (pin P H f).card * W.card ≤ _
    simp [eq]
  obtain ⟨q,hq⟩ := he
  obtain ⟨hq,eq⟩ := mem_pin.mp hq
  have keep (x : A) (hx : x ∈ H) (p : A ≃ B) (hp : p ∈ Z) (hd : p ∈ Z \ P) :
      force x (f x) p ∈ Z \ P := by
    rw [← eq x hx]
    refine mem_sdiff.mpr ⟨cl x hx p hp q hq,fun h => (mem_sdiff.mp hd).2 ?_⟩
    refine mem_pin.mpr ⟨(mem_filter.mp hp).1,fun y hy => ?_⟩
    have h' := (mem_pin.mp h).2 y hy
    change swap (p x) (q x) (p y) = a y at h'
    have d : q x ≠ a y := fun e => (mem_filter.mp hq).2 x hx
      (mem_image.mpr ⟨y,hy,e.symm⟩)
    have e : p x ≠ a y := fun e => (mem_filter.mp hp).2 x hx
      (mem_image.mpr ⟨y,hy,e.symm⟩)
    have t := congrArg (swap (p x) (q x)) h'
    rw [swap_apply_of_ne_of_ne e.symm d.symm] at t
    simpa using t
  have b := conditioning H cl f (Z \ P) keep
  have ez : Z \ (Z \ P) = P := by
    ext p
    simp only [mem_sdiff]
    exact ⟨fun h => by_contra fun e => h.2 ⟨h.1,e⟩,fun h => ⟨sub h,fun a => a.2 h⟩⟩
  have ep : pin Z H f \ (Z \ P) = pin P H f := by
    rw [← show pin (Z \ (Z \ P)) H f = pin P H f by rw [ez]]
    ext p
    simp only [mem_pin,mem_sdiff]
    tauto
  rw [ez,ep] at b
  have m : pin Z H f ⊆ pin W H f := fun _ h =>
    mem_pin.mpr ⟨(mem_filter.mp (mem_pin.mp h).1).1,(mem_pin.mp h).2⟩
  change (pin P H f).card * W.card ≤ 2 * _ * P.card
  change W.card ≤ 2 * Z.card at half
  linarith only [b,Nat.mul_le_mul_left (pin P H f).card half,
    Nat.mul_le_mul_right P.card (card_le_card m)]

/-- Extend disjoint preliminary menus to a single admissible permutation. -/
theorem extend_placed (hw : Closed W) (hne : W.Nonempty)
    (H : V → Finset A) (D : V → Finset (A ≃ B)) (T : Finset V) (U : Finset B)
    (slots : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → Disjoint (H v) (H w))
    (placed : Placed (fun v m => ∃ p ∈ W, p ∉ D v ∧ (H v).image p = m) T U) :
    ∃ q ∈ W, (T.biUnion H).image q = U ∧
      ∀ v ∈ T, ∃ p ∈ W, p ∉ D v ∧ ∀ x ∈ H v, q x = p x := by
  obtain ⟨m,hm,hd,rfl⟩ := placed
  have fill (S : Finset V) (s : S ⊆ T) :
      ∃ q ∈ W, ∀ v ∈ S, ∃ p ∈ W, p ∉ D v ∧ (H v).image p = m v ∧
        ∀ x ∈ H v, q x = p x := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨q,hq⟩ := hne
      exact ⟨q,hq,by simp⟩
    | @insert v S vs ih =>
      have vt := s (mem_insert_self _ _)
      have st : S ⊆ T := fun _ h => s (mem_insert_of_mem h)
      obtain ⟨q,hq,h⟩ := ih st
      obtain ⟨p,hp,hn,he⟩ := hm v vt
      have aux (X : Finset A) (xs : X ⊆ H v) :
          ∃ r ∈ W, (∀ x ∈ X, r x = p x) ∧ ∀ w ∈ S, ∀ y ∈ H w, r y = q y := by
        induction X using Finset.induction_on with
        | empty => exact ⟨q,hq,by simp⟩
        | @insert x X hx ih =>
          have xh := xs (mem_insert_self _ _)
          obtain ⟨r,hr,er,eq⟩ := ih fun _ h => xs (mem_insert_of_mem h)
          refine ⟨_,hw r hr p hp x,?_,?_⟩
          · intro y hy
            rw [trans_apply]
            rcases mem_insert.mp hy with rfl|hy
            · rw [swap_apply_left]
            have d : y ≠ x := fun e => hx (e ▸ hy)
            have e : r y ≠ p x := by rw [er y hy]; exact p.injective.ne d
            rw [swap_apply_of_ne_of_ne (r.injective.ne d) e,er y hy]
          · intro w ws y yh
            have d : w ≠ v := fun e => vs (e ▸ ws)
            have e : y ≠ x := fun a =>
              disjoint_left.mp (slots w (st ws) v vt d) yh (a.symm ▸ xh)
            obtain ⟨u,_,_,hu,eu⟩ := h w ws
            have a : r y ∈ m w := by rw [eq w ws y yh,eu y yh,← hu]; exact mem_image_of_mem _ yh
            have b : p x ∈ m v := by rw [← he]; exact mem_image_of_mem _ xh
            have g : r y ≠ p x := fun z =>
              disjoint_left.mp (hd w (st ws) v vt d) a (z.symm ▸ b)
            rw [trans_apply,swap_apply_of_ne_of_ne (r.injective.ne e) g,eq w ws y yh]
      obtain ⟨r,hr,er,eq⟩ := aux _ (Subset.refl _)
      refine ⟨r,hr,fun w ws => ?_⟩
      rcases mem_insert.mp ws with rfl|ws
      · exact ⟨p,hp,hn,he,er⟩
      obtain ⟨u,hu,hnu,eu,e⟩ := h w ws
      exact ⟨u,hu,hnu,eu,fun x hx => (eq w ws x hx).trans (e x hx)⟩
  obtain ⟨q,hq,h⟩ := fill T (Subset.refl _)
  refine ⟨q,hq,?_,?_⟩
  · rw [biUnion_image]
    apply biUnion_congr rfl
    intro v hv
    obtain ⟨p,_,_,e,hp⟩ := h v hv
    exact (image_congr hp).trans e
  · intro v hv
    obtain ⟨p,hp,hn,_,e⟩ := h v hv
    exact ⟨p,hp,hn,e⟩

/-- Use the original (unconditioned) counts to control the residual
permutations, at cost a factor two. -/
theorem finish_ordered {d C : ℕ} (hw : Closed W) (a : A ≃ B) (ha : a ∈ W)
    (S : Finset A) (s : I → Finset A) (f : I → A → B) (board : I → V)
    (same : ∀ i j, ∀ x ∈ s i, x ∈ s j → board i = board j)
    (width : ∀ i, (s i).card ≤ C) (hd : 8*(C+1) ≤ d)
    (dis : ∀ i, Disjoint S (s i))
    (half : ∀ i, W.card ≤ 2 * (safe W (s i) (S.image a)).card)
    (boards : ∀ v (U : Finset I), (∀ j ∈ U, board j = v) →
      d * ∑ j ∈ U, (pin W (s j) (f j)).card ≤ W.card)
    (groups : ∀ b (U : Finset I), (∀ j ∈ U, ∃ y ∈ s j, f j y = b) →
      d * ∑ j ∈ U, (pin W (s j) (f j)).card ≤ W.card)
    (E : Finset I) :
    ∃ p ∈ pin W S a, ∀ i ∈ E, ∃ x ∈ s i, p x ≠ f i x := by
  let P := pin W S a
  let n := fun j => (pin W (s j) (f j)).card
  let z := fun j => 2*(n j : ℝ)*(W.card : ℝ)⁻¹
  have w : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr (show W.Nonempty from ⟨a,ha⟩)
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have dz : 8*((C : ℝ)+1) ≤ d := by exact_mod_cast hd
  have load (U : Finset I) (h : d * ∑ j ∈ U, n j ≤ W.card) :
      ∑ j ∈ U, z j ≤ 2/(d:ℝ) := by
    have m := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_mul,Nat.cast_sum] at m
    unfold z
    rw [← sum_mul,← mul_sum,← div_eq_mul_inv,div_le_div_iff₀ w dp]
    linarith only [m]
  have b (v) (U : Finset I) (h : ∀ j ∈ U, board j = v) := load U (boards v U h)
  have g (y) (U : Finset I) (h : ∀ j ∈ U, ∃ x ∈ s j, f j x = y) := load U (groups y U h)
  have pos (i : I) : 0 ≤ z i := by unfold z; positivity
  refine menu_avoidance (hw.pin_closed S a) ⟨a,mem_pin.mpr ⟨ha,fun _ _ => rfl⟩⟩
    s f z ?_ ?_ ?_ E
  · intro i
    have m := Nat.cast_le (α := ℝ) |>.mpr (residual hw S (s i) a (f i) (dis i) (half i))
    push_cast at m
    unfold z n
    rw [← div_eq_mul_inv,div_mul_eq_mul_div]
    exact (le_div_iff₀ w).mpr m
  · intro i
    have m := b (board i) {i} (by simp)
    rw [sum_singleton] at m
    have y : 2/(d:ℝ) ≤ 1/4 := by
      rw [div_le_iff₀ dp]; linarith [Nat.cast_nonneg (α := ℝ) C]
    linarith
  · intro i U h
    apply (load_bound s f board z _ pos same b g i U h).trans
    rw [← mul_div_assoc,div_le_iff₀ dp]
    have l := Nat.cast_le (α := ℝ) |>.mpr (width i)
    linarith

/-- Expand arbitrary forbidden board events into *distinct* ordered
menus. The group load is computed on the original permutation space. -/
theorem finish {d C : ℕ} (hw : Closed W) (a : A ≃ B) (ha : a ∈ W)
    (S : Finset A) (H : V → Finset A) (D : V → Finset (A ≃ B)) (X : Finset V)
    (locality : ∀ v ∈ X, ∀ p ∈ W, ∀ q ∈ W, (∀ x ∈ H v, p x = q x) → p ∈ D v → q ∈ D v)
    (slots : ∀ v ∈ X, ∀ w ∈ X, v ≠ w → Disjoint (H v) (H w))
    (width : ∀ v, (H v).card ≤ C) (hd : 8*(C+1) ≤ d)
    (dis : ∀ v ∈ X, Disjoint S (H v))
    (half : ∀ v ∈ X, W.card ≤ 2 * (safe W (H v) (S.image a)).card)
    (boards : ∀ v ∈ X, d * (D v).card ≤ W.card)
    (groups : ∀ b ∉ S.image a, d * ∑ v ∈ X, (hit (D v) (H v) b).card ≤ W.card) :
    ∃ p ∈ pin W S a, ∀ v ∈ X, p ∉ D v := by
  let P := pin W S a
  let code := fun (v : V) (p : A ≃ B) => (v,(H v).image fun x => (x,p x))
  let E := X.biUnion fun v => (P ∩ D v).image (code v)
  let b := fun i : ↥E => i.val.1
  have rep (i : ↥E) : ∃ p ∈ P ∩ D (b i), code (b i) p = i.val := by
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp i.property
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    have eq : b i = v := congrArg Prod.fst e.symm
    rw [eq]; exact ⟨p,hp,e⟩
  choose f hf ef using rep
  have bx (i : ↥E) : b i ∈ X := by
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp i.property
    obtain ⟨p,_,e⟩ := mem_image.mp h
    exact (show v = b i from congrArg Prod.fst e) ▸ hv
  let s := fun i : ↥E => H (b i)
  let A₀ := fun i : ↥E => pin W (s i) (f i)
  have info (i : ↥E) (q : A ≃ B) (hq : q ∈ A₀ i) :
      q ∈ D (b i) ∧ code (b i) q = i.val := by
    obtain ⟨hp,hd⟩ := mem_inter.mp (hf i)
    obtain ⟨hwq,e⟩ := mem_pin.mp hq
    refine ⟨locality _ (bx i) _ (mem_pin.mp hp).1 _ hwq (fun x hx => (e x hx).symm) hd,?_⟩
    rw [← ef i]
    exact Prod.ext rfl (image_congr fun x hx => Prod.ext rfl (e x hx))
  have sum (v : V) (U : Finset ↥E) (hu : ∀ i ∈ U, b i = v) (Z : Finset (A ≃ B))
      (sub : ∀ i ∈ U, ∀ q ∈ A₀ i, q ∈ Z) :
      ∑ i ∈ U, (A₀ i).card ≤ Z.card := by
    have h : (↑U : Set ↥E).PairwiseDisjoint A₀ := by
      intro i hi j hj ij
      refine disjoint_left.mpr fun q qi qj => ij (Subtype.ext ?_)
      rw [← (info i q qi).2,← (info j q qj).2,hu i hi,hu j hj]
    rw [← card_biUnion h]
    exact card_le_card (biUnion_subset.mpr fun i hi q hq => sub i hi q hq)
  have same (i j : ↥E) (x : A) (hi : x ∈ s i) (hj : x ∈ s j) : b i = b j :=
    by_contra fun h => disjoint_left.mp (slots _ (bx i) _ (bx j) h) hi hj
  have bb (v : V) (U : Finset ↥E) (hu : ∀ i ∈ U, b i = v) :
      d * ∑ i ∈ U, (A₀ i).card ≤ W.card := by
    by_cases e : U.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp e]
    obtain ⟨i,hi⟩ := e
    apply le_trans _ (boards v ((hu i hi) ▸ bx i))
    exact Nat.mul_le_mul_left _ (sum v U hu (D v) fun j hj q hq => (hu j hj) ▸ (info j q hq).1)
  have gg (g : B) (U : Finset ↥E) (hu : ∀ i ∈ U, ∃ y ∈ s i, f i y = g) :
      d * ∑ i ∈ U, (A₀ i).card ≤ W.card := by
    by_cases e : U.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp e]
    obtain ⟨i,hi⟩ := e
    obtain ⟨y,hy,ey⟩ := hu i hi
    have gn : g ∉ S.image a := by
      intro h
      obtain ⟨x,hx,ex⟩ := mem_image.mp h
      have eq := (mem_pin.mp (mem_inter.mp (hf i)).1).2 x hx
      exact disjoint_left.mp (dis _ (bx i)) hx
        (((f i).injective (eq.trans (ex.trans ey.symm))).symm ▸ hy)
    apply le_trans _ (groups g gn)
    apply Nat.mul_le_mul_left
    rw [← sum_fiberwise_of_maps_to (s := U) (g := b) (t := X) (fun j _ => bx j)]
    refine sum_le_sum fun v hv => sum v _ (fun j hj => (mem_filter.mp hj).2) _ ?_
    intro j hj q hq
    obtain ⟨hj,e⟩ := mem_filter.mp hj
    obtain ⟨z,hz,ez⟩ := hu j hj
    subst v
    refine mem_filter.mpr ⟨(info j q hq).1,?_⟩
    rw [← ez,← (mem_pin.mp hq).2 z hz,q.symm_apply_apply]; exact hz
  obtain ⟨p,hp,h⟩ := finish_ordered hw a ha S s (fun i => ⇑(f i)) b same
    (fun i => width _) hd (fun i => dis _ (bx i)) (fun i => half _ (bx i)) bb gg univ
  refine ⟨p,hp,fun v hv bad => ?_⟩
  let i : ↥E := ⟨code v p,mem_biUnion.mpr
    ⟨v,hv,mem_image_of_mem _ (mem_inter.mpr ⟨hp,bad⟩)⟩⟩
  obtain ⟨x,hx,hne⟩ := h i (mem_univ _)
  have e : (H v).image (fun x => (x,f i x)) = (H v).image (fun x => (x,p x)) :=
    congrArg Prod.snd (ef i)
  have m : (x,f i x) ∈ (H v).image (fun x => (x,p x)) := by
    rw [← e]; exact mem_image_of_mem _ hx
  obtain ⟨y,_,ey⟩ := mem_image.mp m
  exact hne ((congrArg p (congrArg Prod.fst ey)).symm.trans (congrArg Prod.snd ey))

theorem incidence [Fintype B] (D : Finset (A ≃ B)) (H : Finset A) :
    ∑ g, (hit D H g).card = D.card * H.card := by
  have e (p : A ≃ B) : (univ.filter fun g => p.symm g ∈ H) = H.image p := by
    ext g
    simp
    constructor
    · intro h; exact ⟨_,h,p.apply_symm_apply g⟩
    · rintro ⟨x,hx,rfl⟩; simpa
  calc
    _ = ∑ p ∈ D, (univ.filter fun g => p.symm g ∈ H).card := by
      simp only [hit,card_filter]; exact sum_comm
    _ = ∑ _p ∈ D, H.card := sum_congr rfl fun p _ => by rw [e,card_image_of_injective _ p.injective]
    _ = _ := by simp

/-- Finite left-word permutation lemma. The forbidden sets are arbitrary
local events on disjoint boards. Take d = 100C, t = 1000s and m = 3s.
The last three hypotheses exclude a full board, two heavy boards, and
too few inactive boards, respectively. -/
theorem avoid_forbidden [Fintype B] {r C t d m : ℕ}
    (hw : Closed W) (hne : W.Nonempty) (X : Finset V)
    (H : V → Finset A) (D : V → Finset (A ≃ B)) (R : B → Finset B)
    (locality : ∀ v ∈ X, ∀ p ∈ W, ∀ q ∈ W, (∀ x ∈ H v, p x = q x) → p ∈ D v → q ∈ D v)
    (slots : ∀ v ∈ X, ∀ w ∈ X, v ≠ w → Disjoint (H v) (H w))
    (width : ∀ v, (H v).card ≤ C)
    (pool : ∀ g, g ∈ R g) (symm : ∀ g, Symmetric W (R g))
    (size : ∀ g, r*C ≤ 8*(R g).card)
    (large : ∀ g, 2 ≤ (R g).card)
    (quota : ∀ v ∈ X, ∀ g, ∀ p ∈ W,
      (R g).card ≤ 2*r*((R g).filter fun h => p.symm h ∈ H v).card)
    (tpos : 0 < t) (hd : 8*(C+1) ≤ d)
    (scale : 32*t*((d*m*(C+1))*C) < r)
    (total : ∑ v ∈ X, (D v).card ≤ m*W.card)
    (possible : ∀ v ∈ X, (D v).card < W.card)
    (one : ∀ v ∈ X, ∀ w ∈ X, t*W.card < t*(D v).card + W.card →
      t*W.card < t*(D w).card + W.card → v = w)
    (many : d*m*(C+1) ≤ (X.filter fun v => 4*r*(D v).card < W.card).card) :
    ∃ p ∈ W, ∀ v ∈ X, p ∉ D v := by
  let F := X.filter fun v => 4*r*(D v).card < W.card
  let M := X.filter fun v => W.card ≤ d*(D v).card
  let cost := fun g => ∑ v ∈ X, (hit (D v) (H v) g).card
  let L := univ.filter fun g => W.card ≤ d*cost g
  have mx : M ⊆ X := filter_subset _ _
  have fx : F ⊆ X := filter_subset _ _
  have mb : M.card * W.card ≤ d*(m*W.card) := by
    calc
      _ = ∑ _v ∈ M, W.card := by simp
      _ ≤ ∑ v ∈ M, d*(D v).card := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset_of_nonneg mx
          (fun _ _ _ => Nat.zero_le _)).trans total)
  have lb : L.card * W.card ≤ d*(m*W.card*C) := by
    calc
      _ = ∑ _g ∈ L, W.card := by simp
      _ ≤ ∑ g ∈ L, d*cost g := sum_le_sum fun g hg => (mem_filter.mp hg).2
      _ ≤ ∑ g, d*cost g := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = d * ∑ v ∈ X, (D v).card * (H v).card := by
        unfold cost; rw [← mul_sum,sum_comm]; simp only [incidence]
      _ ≤ d * ∑ v ∈ X, (D v).card * C :=
        Nat.mul_le_mul_left _ (sum_le_sum fun v _ => Nat.mul_le_mul_left _ (width v))
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right C total)
  have budget : M.card+L.card ≤ d*m*(C+1) := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hne)
    linarith only [mb,lb]
  have bound := (Nat.mul_le_mul_left (32*t) (Nat.mul_le_mul_right C budget)).trans_lt scale
  obtain ⟨T,U,hp,mt,tm,lu,tc⟩ := allocate M F L H D R width (budget.trans many)
    pool symm size large (fun v hv g _ => quota v (fx hv) g) tpos bound
    (fun v hv => possible v (mx hv)) (fun v hv w hw => one v (mx hv) w (mx hw))
    (fun v hv => (mem_filter.mp hv).2)
  have tx := tm.trans (union_subset mx fx)
  obtain ⟨a,ha,ea,ok⟩ := extend_placed hw hne H D T U
    (fun v hv w hw => slots v (tx hv) w (tx hw)) hp
  let S := T.biUnion H
  have uc : U.card ≤ (M.card+L.card)*C := by
    apply le_trans _ (Nat.mul_le_mul_right C tc)
    apply hp.size
    rintro v _ ⟨p,_,_,rfl⟩
    exact card_image_le.trans (width v)
  have half (v : V) (_ : v ∈ X \ T) : W.card ≤ 2 * (safe W (H v) (S.image a)).card := by
    rw [show S.image a = U from ea]
    refine safe_size _ _ (d := 8) (r := r) (by omega) (fun g _ =>
      hit_upper (symm g) _ _ (pool g) ((Nat.mul_le_mul_left r (width v)).trans (size g))) ?_
    linarith only [uc,bound,Nat.mul_le_mul_right ((M.card+L.card)*C) tpos,Nat.zero_le U.card]
  have dis (v : V) (hv : v ∈ X \ T) : Disjoint S (H v) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (slots w (tx hw) v (mem_sdiff.mp hv).1
      (fun e => (mem_sdiff.mp hv).2 (e ▸ hw))) hx hy
  have bb (v : V) (hv : v ∈ X \ T) : d*(D v).card ≤ W.card :=
    le_of_not_ge fun h => (mem_sdiff.mp hv).2 (mt (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩))
  have gg (g : B) (hg : g ∉ S.image a) :
      d * ∑ v ∈ X \ T, (hit (D v) (H v) g).card ≤ W.card := by
    rw [show S.image a = U from ea] at hg
    have m : d * cost g ≤ W.card :=
      le_of_not_ge fun h => hg (lu (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact (Nat.mul_le_mul_left d (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => Nat.zero_le _))).trans m
  obtain ⟨p,hp,good⟩ := finish hw a ha S H D (X \ T)
    (fun v hv => locality v (mem_sdiff.mp hv).1)
    (fun v hv w hw => slots v (mem_sdiff.mp hv).1 w (mem_sdiff.mp hw).1)
    width hd dis half bb gg
  obtain ⟨hp,e⟩ := mem_pin.mp hp
  refine ⟨p,hp,fun v hv h => ?_⟩
  by_cases vt : v ∈ T
  · obtain ⟨q,hq,hn,eq⟩ := ok v vt
    exact hn (locality v hv p hp q hq
      (fun x hx => (e x (mem_biUnion.mpr ⟨v,vt,hx⟩)).trans (eq x hx)) h)
  exact good v (mem_sdiff.mpr ⟨hv,vt⟩) h

/-- Standalone typed permutation version. Type pools and slot counts
are computed directly from the two type maps. A single initial compatible
bijection witnesses that the counts balance. -/
theorem typed_avoidance [Fintype B] [Fintype (A ≃ B)] {r C t d m : ℕ}
    (a : A → K) (b : B → K) (initial : A ≃ B) (balanced : ∀ x, b (initial x) = a x)
    (X : Finset V) (H : V → Finset A) (D : V → Finset (A ≃ B))
    (locality : ∀ v ∈ X, ∀ p ∈ typed a b, ∀ q ∈ typed a b, (∀ x ∈ H v, p x = q x) →
      p ∈ D v → q ∈ D v)
    (slots : ∀ v ∈ X, ∀ w ∈ X, v ≠ w → Disjoint (H v) (H w))
    (width : ∀ v, (H v).card ≤ C)
    (size : ∀ g, r*C ≤ 8*(univ.filter fun h => b h = b g).card)
    (large : ∀ g, 2 ≤ (univ.filter fun h => b h = b g).card)
    (quota : ∀ v ∈ X, ∀ g, (univ.filter fun h => b h = b g).card ≤
      2*r*((H v).filter fun x => a x = b g).card)
    (tpos : 0 < t) (hd : 8*(C+1) ≤ d)
    (scale : 32*t*((d*m*(C+1))*C) < r)
    (total : ∑ v ∈ X, (D v).card ≤ m*(typed a b).card)
    (possible : ∀ v ∈ X, (D v).card < (typed a b).card)
    (one : ∀ v ∈ X, ∀ w ∈ X,
      t*(typed a b).card < t*(D v).card + (typed a b).card →
      t*(typed a b).card < t*(D w).card + (typed a b).card → v = w)
    (many : d*m*(C+1) ≤ (X.filter fun v => 4*r*(D v).card < (typed a b).card).card) :
    ∃ p : A ≃ B, (∀ x, b (p x) = a x) ∧ ∀ v ∈ X, p ∉ D v := by
  let R := fun g => univ.filter fun h => b h = b g
  have symm (g) : Symmetric (typed a b) (R g) :=
    symmetric_typed a b fun h hh j hj => (mem_filter.mp hh).2.trans (mem_filter.mp hj).2.symm
  have lower (v) (hv : v ∈ X) (g) (p : A ≃ B) (hp : p ∈ typed a b) :
      (R g).card ≤ 2*r*((R g).filter fun h => p.symm h ∈ H v).card := by
    refine (quota v hv g).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn p ?_ p.injective.injOn))
    intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hp).2 x).trans e⟩,by simpa⟩
  obtain ⟨p,hp,h⟩ := avoid_forbidden (typed_closed a b)
    ⟨initial,mem_filter.mpr ⟨mem_univ _,balanced⟩⟩ X H D R locality slots width
    (fun g => mem_filter.mpr ⟨mem_univ _,rfl⟩) symm size large lower tpos hd scale total
    possible one many
  exact ⟨p,(mem_filter.mp hp).2,h⟩
end Biclique.Permutation
