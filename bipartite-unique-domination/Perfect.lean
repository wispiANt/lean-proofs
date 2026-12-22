module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.ByContra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Perfectly dominated bipartite graphs

The two summands index the centers on the two sides. We work on an arbitrary
finite vertex type. The owner of a center is itself (via its index), and the
owner of any other vertex is its unique neighboring center.
-/
namespace Perfect
open Finset
open scoped Classical
noncomputable section

abbrev C (a b : ℕ) := Fin a ⊕ Fin b
variable {a b : ℕ} {V : Type} [Fintype V]

def side : C a b → Bool := Sum.elim (fun _ => false) (fun _ => true)

structure Stars (a b : ℕ) (V : Type) where
  root : C a b → V
  own : V → C a b
  section_root : ∀ i, own (root i) = i

def Dom (G : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x, ∃ y ∈ S, x = y ∨ G x y

def Connected (G : V → V → Prop) : Prop :=
  ∀ S : V → Prop, (∀ x y, S x → G x y → S y) → ∀ x y, S x → S y

namespace Stars
variable (s : Stars a b V) (G : V → V → Prop)

def leaf (x : V) := x ≠ s.root (s.own x)
def pool (i : C a b) := univ.filter fun x => s.own x = i ∧ s.leaf x
def D := univ.image s.root

@[simp] lemma mem_pool {x : V} {i} : x ∈ s.pool i ↔ s.own x = i ∧ s.leaf x := by
  simp [pool]

omit [Fintype V] in
@[simp] lemma not_leaf (i) : ¬s.leaf (s.root i) := by simp [leaf, s.section_root]

omit [Fintype V] in
lemma outside {x} (h : s.leaf x) : x ∉ s.D := by
  rintro hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact s.not_leaf i h

omit [Fintype V] in
lemma cardD : s.D.card = a + b := by
  have hi : Function.Injective s.root := Function.LeftInverse.injective s.section_root
  simp [D, card_image_of_injective _ hi, C]

/-- Exactly the star edges and arbitrary opposite-side leaf edges. -/
structure PerfectGraph : Prop where
  sym : ∀ {x y}, G x y → G y x
  star : ∀ i x, G (s.root i) x ↔ x ∈ s.pool i
  cross : ∀ {x y}, s.leaf x → s.leaf y → G x y → side (s.own x) ≠ side (s.own y)

def UniqueMin := Dom G s.D ∧ ∀ S, Dom G S → S.card ≤ s.D.card → S = s.D

def color (x : V) := if s.leaf x then !(side (s.own x)) else side (s.own x)

variable {s G}

/-- A bipartite graph with an indexed independent set of centers and
exactly one center neighbor per outside vertex admits the owner description.
No hypothesis on the edges between leaves is needed. -/
theorem of_perfect (G : V → V → Prop) (sym : ∀ {x y}, G x y → G y x)
    (col : V → Bool) (bip : ∀ {x y}, G x y → col x ≠ col y)
    (r : C a b → V) (inj : Function.Injective r) (colors : ∀ i, col (r i) = side i)
    (indep : ∀ i j, ¬G (r i) (r j))
    (perfect : ∀ x, x ∉ univ.image r → ∃! i, G (r i) x) :
    ∃ s : Stars a b V, s.root = r ∧ s.PerfectGraph G := by
  have h : ∀ x, ∃! i, r i = x ∨ G (r i) x := by
    intro x
    by_cases hx : x ∈ univ.image r
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,.inl rfl,fun j e => e.elim (fun h => inj h) (fun t => (indep j i t).elim)⟩
    obtain ⟨i,hi,u⟩ := perfect x hx
    exact ⟨i,.inr hi,fun j e => e.elim
      (fun t => (hx (mem_image.mpr ⟨j,mem_univ _,t⟩)).elim) (u j)⟩
  let f := fun x => (h x).choose
  have hf : ∀ x, r (f x) = x ∨ G (r (f x)) x := fun x => (h x).choose_spec.1
  have uniq : ∀ x i, r i = x ∨ G (r i) x → i = f x := fun x => (h x).choose_spec.2
  let u : Stars a b V := ⟨r,f,fun i => (uniq _ _ (.inl rfl)).symm⟩
  have edge : ∀ x, u.leaf x → G (r (f x)) x :=
    fun x l => (hf x).resolve_left fun e => l e.symm
  refine ⟨u,rfl,sym,?_,?_⟩
  · intro i x
    rw [mem_pool]
    constructor
    · intro e
      refine ⟨(uniq x i (.inr e)).symm, fun he => indep i (f x) ?_⟩
      exact Eq.mp (congrArg (G (r i)) he) e
    rintro ⟨rfl,l⟩
    exact edge x l
  intro x y hx hy e
  change side (f x) ≠ side (f y)
  rw [← colors, ← colors]
  have p := bip (edge x hx)
  have q := bip (edge y hy)
  have t := bip e
  exact (show ∀ w x y z : Bool, w ≠ x → y ≠ z → x ≠ z → w ≠ y by decide) _ _ _ _ p q t

lemma PerfectGraph.bipartite (g : s.PerfectGraph G) {x y} (e : G x y) :
    s.color x ≠ s.color y := by
  by_cases hx : s.leaf x
  · by_cases hy : s.leaf y
    · simpa [color, hx, hy] using g.cross hx hy e
    have hy' := not_ne_iff.mp hy
    have h := (s.mem_pool.mp ((g.star (s.own y) x).mp (hy' ▸ g.sym e))).1
    simp [color, hx, hy, h]
  have hx' := not_ne_iff.mp hx
  have h := s.mem_pool.mp ((g.star (s.own x) y).mp (hx' ▸ e))
  simp [color, hx, h.2, h.1]

lemma PerfectGraph.dominates (g : s.PerfectGraph G) : Dom G s.D := by
  intro x
  refine ⟨_, mem_image_of_mem s.root (mem_univ (s.own x)), ?_⟩
  by_cases h : x = s.root (s.own x)
  · exact .inl h
  exact .inr (g.sym ((g.star _ _).mpr (s.mem_pool.mpr ⟨rfl, h⟩)))

/-- Every small dominating set is a transversal of the closed stars. -/
lemma transversal (g : s.PerfectGraph G) {S} (hd : Dom G S) (hs : S.card ≤ s.D.card) :
    Set.InjOn s.own S := by
  have h : S.image s.own = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x, hx, e⟩ := hd (s.root i)
    refine mem_image.mpr ⟨x, hx, ?_⟩
    rcases e with rfl | e
    · exact s.section_root i
    exact (s.mem_pool.mp ((g.star _ _).mp e)).1
  apply card_image_iff.mp
  refine le_antisymm card_image_le ?_
  rw [h]
  simpa [s.cardD,C] using hs

omit [Fintype V] in
lemma replacement (u : s.UniqueMin G) (f : C a b → V)
    (h : ∀ x, ∃ i, x = f i ∨ G x (f i)) (i) (hi : s.leaf (f i)) : False := by
  have d : Dom G (univ.image f) := by
    intro x
    obtain ⟨j, hj⟩ := h x
    exact ⟨_, mem_image_of_mem f (mem_univ j), hj⟩
  have he := u.2 _ d (card_image_le.trans (by simp [s.cardD, C]))
  exact s.outside hi (he ▸ mem_image_of_mem f (mem_univ i))

lemma pool_lower (g : s.PerfectGraph G) (u : s.UniqueMin G)
    (ni : ∀ x, ∃ y, G x y) (i) : 2 ≤ (s.pool i).card := by
  obtain ⟨x, hx⟩ := ni (s.root i)
  have xm := (g.star _ _).mp hx
  by_contra! h
  let f := fun j => if j = i then x else s.root j
  apply replacement u f _ i (by simpa [f] using (s.mem_pool.mp xm).2)
  intro z
  refine ⟨s.own z, ?_⟩
  by_cases hz : s.own z = i
  · simp only [f, if_pos hz]
    by_cases l : s.leaf z
    · exact .inl (card_le_one_iff.mp (by omega : (s.pool i).card ≤ 1)
        (s.mem_pool.mpr ⟨hz, l⟩) xm)
    exact .inr (by rw [← hz] at hx; exact (not_ne_iff.mp l).symm ▸ hx)
  simp only [f, if_neg hz]
  exact or_iff_not_imp_left.mpr fun l => g.sym ((g.star _ _).mpr (s.mem_pool.mpr ⟨rfl,l⟩))

def block (s : Stars a b V) (G : V → V → Prop) (i j : C a b) :=
  (s.pool i ×ˢ s.pool j).filter fun z => G z.1 z.2

def holes (s : Stars a b V) (G : V → V → Prop) (i j : C a b) :=
  (s.pool i ×ˢ s.pool j) \ s.block G i j

lemma mem_holes {i j x y} :
    (x,y) ∈ s.holes G i j ↔ x ∈ s.pool i ∧ y ∈ s.pool j ∧ ¬G x y := by
  simp only [holes, block, mem_sdiff, mem_filter, mem_product]
  tauto

lemma missing_lower (g : s.PerfectGraph G) (u : s.UniqueMin G)
    {i j} (hne : i ≠ j) :
    min (s.pool i).card (s.pool j).card ≤ (s.holes G i j).card := by
  by_contra! h
  have h₁ : ¬s.pool i ⊆ (s.holes G i j).image Prod.fst :=
    fun e => (lt_min_iff.mp h).1.not_ge ((card_le_card e).trans card_image_le)
  have h₂ : ¬s.pool j ⊆ (s.holes G i j).image Prod.snd :=
    fun e => (lt_min_iff.mp h).2.not_ge ((card_le_card e).trans card_image_le)
  obtain ⟨x, hx, row⟩ := not_subset.mp h₁
  obtain ⟨y, hy, col⟩ := not_subset.mp h₂
  let f := fun k => if k = i then x else if k = j then y else s.root k
  have fi : f i = x := by simp [f]
  have fj : f j = y := by simp [f, hne.symm]
  apply replacement u f _ i (fi.symm ▸ (s.mem_pool.mp hx).2)
  intro z
  by_cases hi : s.own z = i
  · by_cases l : s.leaf z
    · refine ⟨j, .inr ?_⟩
      rw [fj]
      by_contra e
      exact col (mem_image_of_mem Prod.snd (mem_holes.mpr ⟨s.mem_pool.mpr ⟨hi,l⟩, hy,e⟩))
    refine ⟨i, .inr ?_⟩
    rw [fi, not_ne_iff.mp l, hi]
    exact (g.star _ _).mpr hx
  by_cases hj : s.own z = j
  · by_cases l : s.leaf z
    · refine ⟨i, .inr (g.sym ?_)⟩
      rw [fi]
      by_contra e
      exact row (mem_image_of_mem Prod.fst (mem_holes.mpr ⟨hx,s.mem_pool.mpr ⟨hj,l⟩,e⟩))
    refine ⟨j, .inr ?_⟩
    rw [fj, not_ne_iff.mp l, hj]
    exact (g.star _ _).mpr hy
  refine ⟨s.own z, ?_⟩
  simp only [f, if_neg hi, if_neg hj]
  exact or_iff_not_imp_left.mpr fun l => g.sym ((g.star _ _).mpr (s.mem_pool.mpr ⟨rfl,l⟩))

variable (s G)

def p (i : Fin a) := (s.pool (.inl i)).card
def q (j : Fin b) := (s.pool (.inr j)).card
def P := ∑ i, s.p i
def Q := ∑ j, s.q j

def leaves := univ.filter s.leaf

lemma card_leaves : s.leaves.card = s.P + s.Q := by
  rw [card_eq_sum_card_fiberwise (f := s.own) (t := univ) (fun _ _ => mem_univ _),
    Fintype.sum_sum_type]
  simp [P, Q, p, q, pool, leaves, filter_filter, and_comm]

lemma order : Fintype.card V = a + b + s.P + s.Q := by
  have h : s.D = univ \ s.leaves := by
    ext x
    simp only [D, leaves, mem_image, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact s.not_leaf i
    · exact fun e => ⟨_, (not_ne_iff.mp e).symm⟩
  have e := card_sdiff_add_card_eq_card (subset_univ s.leaves)
  rw [← h, cardD, card_leaves, card_univ] at e
  omega

/-- The actual bipartition has sizes a+Q and b+P. -/
lemma parts (c : Bool) :
    (univ.filter fun x => s.color x = c).card =
      if c then b + s.P else a + s.Q := by
  let part := univ.filter fun x => s.color x = c
  have fiber : ∀ i, (part.filter (fun x => s.own x = i)) =
      if side i = c then {s.root i} else s.pool i := by
    intro i
    ext x
    simp only [part, mem_filter, mem_univ, true_and, color]
    by_cases h : s.own x = i
    · by_cases l : s.leaf x
      · have ne : x ≠ s.root i := by simpa [leaf,h] using l
        cases c <;> cases e : side i <;> simp [l,h,e,ne]
      have eq : x = s.root i := by simpa [leaf,h] using l
      cases c <;> cases e : side i <;> simp [e,eq,s.section_root]
    have ne : x ≠ s.root i := fun t => h (by rw [t,s.section_root])
    by_cases hci : side i = c <;> simp [h,ne,hci]
  change part.card = _
  rw [card_eq_sum_card_fiberwise (f := s.own) (t := univ) (fun _ _ => mem_univ _),
    Fintype.sum_sum_type]
  cases c <;> simp [fiber,side,P,Q,p,q,Nat.add_comm]

/-- Orient a star edge from its leaf, and a leaf edge from the pool
of an inl center. This counts each undirected edge once. -/
def starEdges := s.leaves.image (fun x => (x, s.root (s.own x)))
def boxes (ij : Fin a × Fin b) := s.block G (.inl ij.1) (.inr ij.2)
def edges := s.starEdges ∪ univ.biUnion (s.boxes G)

lemma mem_edges (x y : V) :
    (x,y) ∈ s.edges G ↔ (s.leaf x ∧ s.root (s.own x) = y) ∨
      (s.leaf x ∧ s.leaf y ∧ side (s.own x) = false ∧ side (s.own y) = true ∧ G x y) := by
  simp only [edges, starEdges, leaves, boxes, block, mem_union, mem_image, mem_filter,
    mem_univ, true_and, Prod.mk.injEq, mem_biUnion, Prod.exists, mem_product, mem_pool]
  cases ex : s.own x <;> cases s.own y <;> simp [ex,side,and_assoc]

lemma orientation (g : s.PerfectGraph G) (x y : V) :
    (G x y ↔ (x,y) ∈ s.edges G ∨ (y,x) ∈ s.edges G) ∧
    ¬ ((x,y) ∈ s.edges G ∧ (y,x) ∈ s.edges G) := by
  rw [mem_edges, mem_edges]
  have e₁ : G x y ↔ G y x := ⟨g.sym,g.sym⟩
  by_cases hx : s.leaf x
  · by_cases hy : s.leaf y
    · have ne₁ : s.root (s.own x) ≠ y := fun h => hy (by rw [← h, s.section_root])
      have ne₂ : s.root (s.own y) ≠ x := fun h => hx (by rw [← h, s.section_root])
      have cr := g.cross hx hy
      cases h : side (s.own x) <;> cases k : side (s.own y) <;> grind
    have h := not_ne_iff.mp hy
    have e : G x y ↔ s.root (s.own x) = y := by
      rw [e₁, h, g.star, mem_pool]
      exact ⟨fun t => congrArg _ t.1, fun t => ⟨Function.LeftInverse.injective s.section_root t,hx⟩⟩
    simp [hx, hy, e]
  have h := not_ne_iff.mp hx
  have e : G x y ↔ s.leaf y ∧ s.root (s.own y) = x := by
    rw [h, g.star, mem_pool]
    exact ⟨fun t => ⟨t.2, congrArg _ t.1⟩, fun t =>
      ⟨Function.LeftInverse.injective s.section_root t.2,t.1⟩⟩
  simp [hx, e]

lemma count_edges :
    (s.edges G).card = s.P + s.Q + ∑ i, ∑ j, (s.boxes G (i,j)).card := by
  have hb : ∀ {x y ij}, (x,y) ∈ s.boxes G ij →
      (s.own x = .inl ij.1 ∧ s.leaf x) ∧ (s.own y = .inr ij.2 ∧ s.leaf y) := by
    intro x y ij h
    simpa only [mem_product, mem_pool] using (mem_filter.mp h).1
  have dis : Disjoint s.starEdges (univ.biUnion (s.boxes G)) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨ij,_,h⟩ := mem_biUnion.mp hw
    exact s.not_leaf _ (hb h).2.2
  have pair : ((univ : Finset (Fin a × Fin b)) : Set (Fin a × Fin b)).PairwiseDisjoint (s.boxes G) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hi hj
    exact hij (Prod.ext (Sum.inl.inj ((hb hi).1.1.symm.trans (hb hj).1.1))
      (Sum.inr.inj ((hb hi).2.1.symm.trans (hb hj).2.1)))
  rw [edges, card_union_of_disjoint dis, card_biUnion pair, Fintype.sum_prod_type,
    starEdges, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_leaves]

def loss (p : Fin a → ℕ) (q : Fin b → ℕ) := ∑ i, ∑ j, min (p i) (q j)

def optimum (p : Fin a → ℕ) (q : Fin b → ℕ) :=
  (∑ i, p i) + (∑ j, q j) + (∑ i, p i) * (∑ j, q j) - loss p q

lemma accounting :
    (s.edges G).card + (∑ i : Fin a, ∑ j : Fin b, (s.holes G (.inl i) (.inr j)).card) =
    s.P + s.Q + s.P * s.Q := by
  rw [count_edges, add_assoc, P, Q, sum_mul, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [add_comm, holes, boxes, block, card_sdiff_add_card_eq_card (filter_subset _ _), card_product]
  rfl

theorem upper (g : s.PerfectGraph G) (u : s.UniqueMin G) :
    (s.edges G).card ≤ optimum s.p s.q := by
  have h : loss s.p s.q ≤ ∑ i : Fin a, ∑ j : Fin b, (s.holes G (.inl i) (.inr j)).card :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => missing_lower g u (by simp)
  change _ ≤ s.P + s.Q + s.P * s.Q - _
  rw [← accounting s G]
  omega

/-- Ties between opposite sides go to the inl center. -/
def rank (i : C a b) := 2 * (s.pool i).card + (if side i then 1 else 0)

structure Marks where
  mark : C a b → V
  spare : C a b → V
  marked : ∀ i, mark i ∈ s.pool i
  other : ∀ i, spare i ∈ s.pool i
  diff : ∀ i, spare i ≠ mark i

variable {s} (m : s.Marks)
namespace Marks

def plain (x : V) := s.leaf x ∧ x ≠ m.mark (s.own x)

def link (x y : V) :=
  side (s.own x) ≠ side (s.own y) ∧
  ((s.rank (s.own x) < s.rank (s.own y) ∧ m.plain y) ∨
   (s.rank (s.own y) < s.rank (s.own x) ∧ m.plain x))

def adj (x y : V) :=
  (x = s.root (s.own y) ∧ s.leaf y) ∨
  (y = s.root (s.own x) ∧ s.leaf x) ∨
  (s.leaf x ∧ s.leaf y ∧ m.link x y)

lemma graph : s.PerfectGraph m.adj where
  sym := by
    intro x y h
    unfold adj link at *
    grind
  star := by
    intro i x
    simp only [adj, not_leaf, and_false, false_and, or_false, mem_pool]
    exact and_congr ⟨fun h => (Function.LeftInverse.injective s.section_root h).symm,
      fun h => congrArg _ h.symm⟩ Iff.rfl
  cross := by
    intro x y hx hy e
    rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩ | h
    · exact (s.not_leaf _ hx).elim
    · exact (s.not_leaf _ hy).elim
    exact h.2.2.1

lemma between {x y i j} (hx : x ∈ s.pool i) (hy : y ∈ s.pool j) :
    m.adj x y ↔ side i ≠ side j ∧
      ((s.rank i < s.rank j ∧ y ≠ m.mark j) ∨
       (s.rank j < s.rank i ∧ x ≠ m.mark i)) := by
  obtain ⟨hi,l⟩ := s.mem_pool.mp hx
  obtain ⟨hj,k⟩ := s.mem_pool.mp hy
  have a : x ≠ s.root j := fun e => s.not_leaf j (e ▸ l)
  have b : y ≠ s.root i := fun e => s.not_leaf i (e ▸ k)
  simp [adj, link, plain, hi, hj, l, k, a, b]

lemma no_isolates (x : V) : ∃ y, m.adj x y := by
  by_cases h : s.leaf x
  · exact ⟨_, .inr (.inl ⟨rfl,h⟩)⟩
  rw [not_ne_iff.mp h]
  exact ⟨_, (m.graph.star _ _).mpr (m.marked _)⟩

lemma connected (ha : 0 < a) (hb : 0 < b) : Connected m.adj := by
  intro S closed x y hx
  have step : ∀ i j, side i ≠ side j → S (s.root i) → S (s.root j) := by
    intro i j h hi
    have ne : s.rank i ≠ s.rank j := by
      unfold rank
      cases e : side i <;> cases f : side j <;> simp [e,f] at h ⊢ <;> omega
    have e := (m.between (m.other i) (m.other j)).mpr
      ⟨h, (lt_or_gt_of_ne ne).imp (fun t => ⟨t,m.diff j⟩) (fun t => ⟨t,m.diff i⟩)⟩
    exact closed _ _ (closed _ _ (closed _ _ hi ((m.graph.star _ _).mpr (m.other i))) e)
      (m.graph.sym ((m.graph.star _ _).mpr (m.other j)))
  have start : S (s.root (s.own x)) := by
    by_cases h : s.leaf x
    · exact closed _ _ hx (.inr (.inl ⟨rfl,h⟩))
    exact (not_ne_iff.mp h) ▸ hx
  have reach : S (s.root (s.own y)) := by
    by_cases h : side (s.own x) = side (s.own y)
    · let k : C a b := if side (s.own x) then .inl ⟨0,ha⟩ else .inr ⟨0,hb⟩
      have hk : side (s.own x) ≠ side k := by unfold k; cases e : side (s.own x) <;> simp [side]
      exact step k _ (by rw [← h]; exact hk.symm) (step _ _ hk start)
    exact step _ _ h start
  by_cases h : s.leaf y
  · exact closed _ _ reach (.inl ⟨rfl,h⟩)
  exact (not_ne_iff.mp h).symm ▸ reach

/-- If a leaf is selected, another leaf in its pool must be dominated
from a different star. -/
lemma witness {S} (hd : Dom m.adj S) (hs : S.card ≤ s.D.card)
    {x} (hx : x ∈ S) (l : s.leaf x) {z} (hz : z ∈ s.pool (s.own x)) (ne : z ≠ x) :
    ∃ y ∈ S, s.leaf y ∧ m.link z y := by
  have inj := transversal m.graph hd hs
  obtain ⟨ho,hz'⟩ := s.mem_pool.mp hz
  obtain ⟨y,hy,e⟩ := hd z
  rcases e with rfl | ⟨rfl,_⟩ | ⟨ey,_⟩ | h
  · exact (ne (inj hy hx ho)).elim
  · exact (s.not_leaf _ hz').elim
  · have eq := inj hy hx (by rw [ey, s.section_root, ho])
    exact (s.not_leaf _ (show s.leaf (s.root (s.own z)) from (eq.symm.trans ey) ▸ l)).elim
  exact ⟨y,hy,h.2⟩

theorem unique : s.UniqueMin m.adj := by
  refine ⟨m.graph.dominates, ?_⟩
  intro S hd hs
  have markedOnly : ∀ x ∈ S, s.leaf x → x = m.mark (s.own x) := by
    intro w hw lw
    by_contra nw
    obtain ⟨x,hx,maximal⟩ := exists_max_image (S.filter m.plain) (fun x => s.rank (s.own x))
      ⟨w,mem_filter.mpr ⟨hw,lw,nw⟩⟩
    obtain ⟨hxs,l,n⟩ := mem_filter.mp hx
    obtain ⟨y,hy,_,_,e⟩ := m.witness hd hs hxs l (m.marked _) n.symm
    have ho := (s.mem_pool.mp (m.marked (s.own x))).1
    rw [ho] at e
    rcases e with ⟨lt,p⟩ | ⟨_,_,ne⟩
    · exact lt.not_ge (maximal y (mem_filter.mpr ⟨hy,p⟩))
    exact ne (by rw [ho])
  have none : ∀ x ∈ S, ¬s.leaf x := by
    intro w hw lw
    obtain ⟨x,hx,minimal⟩ := exists_min_image (S.filter s.leaf) (fun x => s.rank (s.own x))
      ⟨w,mem_filter.mpr ⟨hw,lw⟩⟩
    obtain ⟨hxs,l⟩ := mem_filter.mp hx
    have ne := (m.diff (s.own x))
    obtain ⟨y,hy,ly,_,e⟩ := m.witness hd hs hxs l (m.other _)
      (fun h => ne (h.trans (markedOnly _ hxs l)))
    rw [(s.mem_pool.mp (m.other (s.own x))).1] at e
    rcases e with ⟨_,_,n⟩ | ⟨lt,_⟩
    · exact n (markedOnly _ hy ly)
    exact lt.not_ge (minimal y (mem_filter.mpr ⟨hy,ly⟩))
  refine (eq_of_subset_of_card_le ?_ hs).symm
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx,e⟩ := hd (s.root i)
  rcases e with e | e
  · exact e.symm ▸ hx
  exact (none _ hx (s.mem_pool.mp ((m.graph.star _ _).mp e)).2).elim

lemma exact_holes (i : Fin a) (j : Fin b) :
    (s.holes m.adj (.inl i) (.inr j)).card = min (s.p i) (s.q j) := by
  by_cases h : s.p i ≤ s.q j
  · have lt : s.rank (.inl i) < s.rank (.inr j) := by
      simp [rank, side]
      unfold p q at h
      omega
    have eq : s.holes m.adj (.inl i) (.inr j) =
        s.pool (.inl i) ×ˢ {m.mark (.inr j)} := by
      ext ⟨x,y⟩
      rw [mem_holes, mem_product, mem_singleton]
      constructor
      · rintro ⟨hx,hy,e⟩
        exact ⟨hx,Classical.byContradiction fun n => e ((m.between hx hy).mpr ⟨by simp [side],.inl ⟨lt,n⟩⟩)⟩
      rintro ⟨hx,rfl⟩
      refine ⟨hx,m.marked _,?_⟩
      rw [m.between hx (m.marked _)]
      simp [lt.not_gt]
    rw [eq, card_product, card_singleton, mul_one, min_eq_left h]
    rfl
  have lt : s.rank (.inr j) < s.rank (.inl i) := by
    simp [rank, side]
    unfold p q at h
    omega
  have eq : s.holes m.adj (.inl i) (.inr j) =
      {m.mark (.inl i)} ×ˢ s.pool (.inr j) := by
    ext ⟨x,y⟩
    rw [mem_holes, mem_product, mem_singleton]
    constructor
    · rintro ⟨hx,hy,e⟩
      exact ⟨Classical.byContradiction fun n => e ((m.between hx hy).mpr ⟨by simp [side],.inr ⟨lt,n⟩⟩),hy⟩
    rintro ⟨rfl,hy⟩
    refine ⟨m.marked _,hy,?_⟩
    rw [m.between (m.marked _) hy]
    simp [lt.not_gt]
  rw [eq, card_product, card_singleton, one_mul, min_eq_right (le_of_not_ge h)]
  rfl

theorem sharp : (s.edges m.adj).card = optimum s.p s.q := by
  change _ = s.P + s.Q + s.P * s.Q - loss s.p s.q
  rw [← accounting s m.adj]
  simp only [m.exact_holes, loss, Nat.add_sub_cancel]

end Marks

/-- Realize arbitrary pool sizes, even when one index type is empty. -/
abbrev Vertex (d : C a b → ℕ) := Σ i, Option (Fin (d i))

def model (d : C a b → ℕ) : Stars a b (Vertex d) where
  root i := ⟨i,none⟩
  own x := x.1
  section_root _ := rfl

lemma model_card (d : C a b → ℕ) (i) : ((model d).pool i).card = d i := by
  let f : Fin (d i) → Vertex d := fun x => ⟨i,some x⟩
  have hi : Function.Injective f := by
    intro x y e
    simpa [f] using e
  have eq : (model d).pool i = univ.image f := by
    ext ⟨j,t⟩
    rw [mem_pool, mem_image]
    change (j = i ∧ _) ↔ _
    constructor
    · rintro ⟨rfl,ht⟩
      cases t with
      | none => exact (ht rfl).elim
      | some x => exact ⟨x,mem_univ _,rfl⟩
    rintro ⟨x,_,e⟩
    cases e
    exact ⟨rfl,by simp [leaf, model]⟩
  rw [eq, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

/-- The extremal number is attained with the given labeled degrees.
When both sides have centers, the witness is connected. -/
theorem attain (p : Fin a → ℕ) (q : Fin b → ℕ) (hp : ∀ i, 2 ≤ p i) (hq : ∀ j, 2 ≤ q j) :
    ∃ (s : Stars a b (Vertex (Sum.elim p q))) (G : Vertex (Sum.elim p q) →
        Vertex (Sum.elim p q) → Prop),
      s.PerfectGraph G ∧ s.UniqueMin G ∧ (∀ x, ∃ y, G x y) ∧
      (0 < a → 0 < b → Connected G) ∧
      s.p = p ∧ s.q = q ∧ (s.edges G).card = optimum p q := by
  let d := Sum.elim p q
  let s := model d
  have sizes : ∀ i, 1 < (s.pool i).card := by
    intro i
    rw [model_card]
    cases i with
    | inl i => exact hp i
    | inr j => exact hq j
  choose u hu v hv ne using fun i => one_lt_card.mp (sizes i)
  let m : s.Marks := ⟨v,u,hv,hu,ne⟩
  have ep : s.p = p := funext fun i => model_card d (.inl i)
  have eq : s.q = q := funext fun j => model_card d (.inr j)
  exact ⟨s,m.adj,m.graph,m.unique,m.no_isolates,m.connected,ep,eq,by rw [m.sharp,ep,eq]⟩

section Split

lemma min_sum {ι : Type} (t : Finset ι) (f : ι → ℕ) (k : ℕ) :
    min (∑ i ∈ t, f i) k ≤ ∑ i ∈ t, min (f i) k := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi, sum_insert hi]
    omega

lemma loss_min (x : Fin a → ℕ) (y : Fin b → ℕ) :
    min (∑ i, x i) (∑ j, y j) ≤ loss x y := by
  refine (min_sum univ x _).trans (sum_le_sum fun i _ => ?_)
  simpa only [min_comm _ (x i)] using min_sum univ y (x i)

lemma add_two_sum {n : ℕ} (x : Fin n → ℕ) :
    (∑ i, (2 + x i)) = 2*n + ∑ i, x i := by
  simp [sum_add_distrib, Nat.mul_comm]

lemma loss_shift (x : Fin a → ℕ) (y : Fin b → ℕ) :
    loss (fun i => 2 + x i) (fun j => 2 + y j) = 2*a*b + loss x y := by
  have h : ∀ i j, min (2+x i) (2+y j) = 2 + min (x i) (y j) := by intros; omega
  simp only [loss, h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul]
  ring

def split (a b P Q : ℕ) := P + Q + P*Q - 2*a*b - min (P-2*a) (Q-2*b)

lemma optimum_le (p : Fin a → ℕ) (q : Fin b → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hq : ∀ j, 2 ≤ q j) :
    optimum p q ≤ split a b (∑ i, p i) (∑ j, q j) := by
  let x := fun i => p i - 2
  let y := fun j => q j - 2
  have ex : p = fun i => 2 + x i := funext fun i => (Nat.add_sub_of_le (hp i)).symm
  have ey : q = fun j => 2 + y j := funext fun j => (Nat.add_sub_of_le (hq j)).symm
  unfold optimum split
  rw [ex, ey, loss_shift, add_two_sum, add_two_sum]
  have := loss_min x y
  omega

theorem fixed_upper (s : Stars a b V) (G : V → V → Prop) (g : s.PerfectGraph G)
    (u : s.UniqueMin G) (ni : ∀ x, ∃ y, G x y) :
    (s.edges G).card ≤ split a b s.P s.Q :=
  (s.upper G g u).trans (optimum_le _ _ (fun _ => pool_lower g u ni _)
    (fun _ => pool_lower g u ni _))

def pile {n : ℕ} (i : Fin n) (r : ℕ) (j : Fin n) := if j = i then r else 0

@[simp] lemma pile_sum {n : ℕ} (i : Fin n) (r : ℕ) : (∑ j, pile i r j) = r := by
  simp [pile]

lemma pile_loss (i : Fin a) (j : Fin b) (r t : ℕ) :
    loss (pile i r) (pile j t) = min r t := by
  have e : ∀ k l, min (pile i r k) (pile j t l) =
      if k = i then (if l = j then min r t else 0) else 0 := by
    intro k l
    by_cases h : k = i <;> by_cases g : l = j <;> simp [pile,h,g]
  have row : ∀ k, (∑ l, min (pile i r k) (pile j t l)) =
      if k = i then min r t else 0 := by
    intro k
    by_cases h : k = i <;> simp [e,h]
  simp [loss,row]

/-- Some connected perfectly dominated graph without isolated vertices, with `a` and `b`
centers as its unique minimum dominating set and pool totals `P`, `Q`, has exactly `E` edges. -/
def Realized (a b P Q E : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (s : Stars a b V) (G : V → V → Prop),
    s.PerfectGraph G ∧ s.UniqueMin G ∧ (∀ x, ∃ y, G x y) ∧ Connected G ∧
    s.P = P ∧ s.Q = Q ∧ (s.edges G).card = E

theorem fixed_attain {P Q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : 2*a ≤ P) (hq : 2*b ≤ Q) :
    Realized a b P Q (split a b P Q) := by
  let i : Fin a := ⟨0,ha⟩
  let j : Fin b := ⟨0,hb⟩
  let p := fun k => 2 + pile i (P-2*a) k
  let q := fun l => 2 + pile j (Q-2*b) l
  have ep : (∑ k, p k) = P := by rw [add_two_sum, pile_sum, Nat.add_sub_of_le hp]
  have eq : (∑ l, q l) = Q := by rw [add_two_sum, pile_sum, Nat.add_sub_of_le hq]
  obtain ⟨s,G,g,u,ni,c,sp,sq,e⟩ := attain p q (fun _ => Nat.le_add_right ..)
    (fun _ => Nat.le_add_right ..)
  refine ⟨_,inferInstance,s,G,g,u,ni,c ha hb,by unfold Stars.P; rw [sp,ep],by unfold Stars.Q; rw [sq,eq],?_⟩
  rw [e, optimum, ep, eq, loss_shift, pile_loss, split, Nat.sub_sub]

end Split

/-! ## Fixed order and domination number

It suffices to search positive splits. A graph with all centers on one
side has only its star edges, and a positive split is feasible for n ≥ 3γ.
-/

def splits (n γ : ℕ) :=
  (range (n+1) ×ˢ range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter
    fun (a,b,P,Q) => 0 < a ∧ 0 < b ∧ 2*a ≤ P ∧ 2*b ≤ Q ∧
      a+b = γ ∧ a+b+P+Q = n

lemma mem_splits {n γ P Q : ℕ} : (a,b,P,Q) ∈ splits n γ ↔
    0 < a ∧ 0 < b ∧ 2*a ≤ P ∧ 2*b ≤ Q ∧ a+b = γ ∧ a+b+P+Q = n := by
  simp only [splits,mem_filter,mem_product,mem_range]
  omega

def value (z : ℕ × ℕ × ℕ × ℕ) := split z.1 z.2.1 z.2.2.1 z.2.2.2

def maximum (n γ : ℕ) := (splits n γ).sup value

theorem maximum_attain {n γ : ℕ} (hg : 2 ≤ γ) (hn : 3*γ ≤ n) :
    ∃ a b P Q, a+b = γ ∧ a+b+P+Q = n ∧ Realized a b P Q (maximum n γ) := by
  have h : (splits n γ).Nonempty :=
    ⟨(1,γ-1,2,n-γ-2),mem_splits.mpr (by omega)⟩
  obtain ⟨⟨a,b,P,Q⟩,hz,he⟩ := exists_mem_eq_sup _ h value
  obtain ⟨ha,hb,hp,hq,e,f⟩ := mem_splits.mp hz
  refine ⟨a,b,P,Q,e,f,?_⟩
  rw [maximum,he]
  exact fixed_attain ha hb hp hq

theorem maximum_upper (s : Stars a b V) (G : V → V → Prop) (g : s.PerfectGraph G)
    (u : s.UniqueMin G) (ni : ∀ x, ∃ y, G x y) (hg : 2 ≤ a+b) :
    (s.edges G).card ≤ maximum (Fintype.card V) (a+b) := by
  have hp : 2*a ≤ s.P := by
    have h := sum_le_sum (s := univ) (fun i _ => pool_lower g u ni (.inl i))
    simpa [P,p,Nat.mul_comm] using h
  have hq : 2*b ≤ s.Q := by
    have h := sum_le_sum (s := univ) (fun j _ => pool_lower g u ni (.inr j))
    simpa [Q,q,Nat.mul_comm] using h
  rw [s.order]
  by_cases pos : 0 < a ∧ 0 < b
  · have hm : (a,b,s.P,s.Q) ∈ splits (a+b+s.P+s.Q) (a+b) :=
      mem_splits.mpr ⟨pos.1,pos.2,hp,hq,rfl,rfl⟩
    exact (s.fixed_upper G g u ni).trans (Finset.le_sup (f := value) hm)
  have empty : s.P * s.Q = 0 := by
    rcases (show a = 0 ∨ b = 0 by omega) with rfl | rfl
    · simp [P]
    · simp [Q]
  obtain ⟨i,j,p,q,e,f,W,inst,t,H,_,_,_,_,ep,eq,ec⟩ :=
    maximum_attain hg (show 3*(a+b) ≤ a+b+s.P+s.Q by omega)
  have h := t.count_edges H
  rw [ep,eq,ec] at h
  have h' := s.accounting G
  rw [empty] at h'
  omega

/-- The edge count of the Case 3 construction in the proof of Theorem 4 of Koch–Narayan, which is
the bound m(n, γ) of their Conjecture 1 at γ = 2a, n = 7a+1+2t for a ≥ 2 and t ≥ 1 (with the Φ
that construction uses; the printed Φ gives a smaller value). -/
def kochNarayan (a t : ℕ) :=
  4*a + 2*a^2 + (a+1)*(2*a+1) + 2*t*(2*a+1) + t*(t+1)

lemma gain (a t : ℕ) (ha : 2 ≤ a) :
    split a a (3*a+1+t) (2*a+t) = kochNarayan a t + (a-1)*t := by
  have h : min (3*a+1+t-2*a) (2*a+t-2*a) = t := by omega
  have k : (a-1)*t + t = a*t := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have e : 3*a+1+t + (2*a+t) + (3*a+1+t)*(2*a+t) =
      kochNarayan a t + a*t + 2*a*a := by unfold kochNarayan; ring
  rw [split,h,e]
  omega

/-- The Case 3 construction is not extremal: a connected graph with the same split has (a-1)t
more edges, so Conjecture 1 fails at γ = 2a ≥ 4, n = 7a+1+2t, t ≥ 1. Theorem 4 itself, an
existence statement, is not contradicted. -/
theorem counterexample (a t : ℕ) (ha : 2 ≤ a) (ht : 1 ≤ t) :
    Realized a a (3*a+1+t) (2*a+t) (kochNarayan a t + (a-1)*t) ∧
    kochNarayan a t < kochNarayan a t + (a-1)*t ∧
    a+a+(3*a+1+t)+(2*a+t) = 7*a+1+2*t ∧ 3*(2*a) ≤ 7*a+1+2*t := by
  refine ⟨?_, Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) ht), by omega, by omega⟩
  rw [← gain a t ha]
  apply fixed_attain <;> omega

/-- Unpack the counterexample to Conjecture 1 with ordinary vertex and domination counts.
The inl centers are on the false side, together with the q leaves. -/
theorem family (a t : ℕ) (ha : 2 ≤ a) (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (s : Stars a a V) (G : V → V → Prop),
      Fintype.card V = 7*a+1+2*t ∧
      (∀ x y, G x y → G y x) ∧ (∀ x y, G x y → s.color x ≠ s.color y) ∧
      (∀ x, ∃ y, G x y) ∧ Connected G ∧
      (univ.filter fun x => s.color x = false).card = 3*a+t ∧
      (univ.filter fun x => s.color x = true).card = 4*a+1+t ∧
      s.D.card = 2*a ∧ s.UniqueMin G ∧
      (∀ x ∈ s.D, ∀ y ∈ s.D, ¬G x y) ∧
      (∀ x ∉ s.D, ∃! y, y ∈ s.D ∧ G x y) ∧
      (s.edges G).card = kochNarayan a t + (a-1)*t ∧
      kochNarayan a t < (s.edges G).card := by
  obtain ⟨⟨V,inst,s,G,g,u,ni,c,p,q,e⟩,lt,n,_⟩ := counterexample a t ha ht
  refine ⟨V,inst,s,G,by rw [s.order,p,q,n],fun _ _ => g.sym,fun _ _ => g.bipartite,
    ni,c,?_,?_,by rw [s.cardD]; omega,u,?_,?_,e,by rw [e]; exact lt⟩
  · rw [parts,q]
    simp
    omega
  · rw [parts,p]
    simp
    omega
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact s.outside (s.mem_pool.mp ((g.star i y).mp h)).2 hy
  intro x hx
  have l : s.leaf x := fun h => hx (mem_image.mpr ⟨_,mem_univ _,h.symm⟩)
  refine ⟨s.root (s.own x),⟨mem_image_of_mem _ (mem_univ _),
    g.sym ((g.star _ _).mpr (s.mem_pool.mpr ⟨rfl,l⟩))⟩,?_⟩
  rintro y ⟨hy,h⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact congrArg s.root (s.mem_pool.mp ((g.star _ _).mp (g.sym h))).1.symm

/-- Along t = a the difference is at least n²/200 for every a ≥ 2. -/
theorem quadratic (a : ℕ) (ha : 2 ≤ a) :
    Realized a a (4*a+1) (3*a) (kochNarayan a a + (a-1)*a) ∧
    (9*a+1)^2 ≤ 200*((a-1)*a) := by
  constructor
  · rw [show 3*a = 2*a+a by omega, show 4*a+1 = 3*a+1+a by omega]
    exact (counterexample a a ha (by omega)).1
  calc
    _ ≤ (10*a)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 100*a*a := by ring
    _ ≤ 200*(a-1)*a := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

example : Realized 2 2 8 5 44 ∧ kochNarayan 2 1 = 43 :=
  ⟨(counterexample 2 1 (by decide) (by decide)).1, rfl⟩

end Stars
end
end Perfect
