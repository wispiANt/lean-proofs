module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! ## Challenge -/
section
/- Hoàng, arXiv:2506.12660v2, Conjecture 4.1 and arXiv:1510.02324v3, Problem 8.2. -/
open SimpleGraph

namespace Hoang

variable {V : Type} (G : SimpleGraph V)

def OddHoleFree : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → IsEmpty (cycleGraph n ↪g G)

def HasEdge : Prop := ∃ x y, G.Adj x y

def IsPerfect : Prop :=
  ∀ S : Set V, (G.induce S).chromaticNumber = (G.induce S).cliqueNum

def PerfectlyDivisible : Prop :=
  ∀ S : Set V, HasEdge (G.induce S) →
    ∃ P : Set V, P ⊆ S ∧ IsPerfect (G.induce P) ∧
      (G.induce (S \ P)).cliqueNum < (G.induce S).cliqueNum

def StrongTarget : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    OddHoleFree H ∧ HasEdge H ∧
      ¬ ∃ P : Set W, IsPerfect (H.induce P) ∧
        (H.induce (Set.univ \ P)).cliqueNum < H.cliqueNum

def Target : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    OddHoleFree H ∧ ¬ PerfectlyDivisible H

end Hoang
end

/-! ## Lists -/
section
/- Finite sampling with replacement. Different seeds may give the same list. -/
namespace Hoang.Lists
open Finset
open scoped Classical

variable {Ω T : Type} [Fintype Ω] [Fintype T]

private theorem union_bound {I X : Type} [DecidableEq X] (s : Finset I) (f : I → Finset X)
    (b : ℕ) (h : ∀ i, (f i).card ≤ b) :
    (s.biUnion f).card ≤ s.card * b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (h a) ih)

variable {r : ℕ}

private def box (i j : Fin r) (x : Ω) (s : Finset Ω) : Finset (Fin r → Ω) :=
  Fintype.piFinset fun k => if k = i then {x} else if k = j then s else univ

private theorem box_card (i j : Fin r) (hij : i ≠ j) (x : Ω) (s : Finset Ω) :
    (box i j x s).card = Fintype.card Ω ^ (r - 2) * s.card := by
  let f := fun k : Fin r => (if k = i then {x} else if k = j then s else univ : Finset Ω).card
  unfold box
  rw [Fintype.card_piFinset]
  change ∏ k, f k = _
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩
  rw [← prod_erase_mul univ f (mem_univ i), ← prod_erase_mul _ f hj]
  have he : (∏ k ∈ (univ.erase i).erase j, f k) =
      ∏ _k ∈ (univ.erase i).erase j, Fintype.card Ω := by
    apply prod_congr rfl
    intro k hk
    simp only [mem_erase] at hk
    simp [f, hk.1, hk.2.1]
  rw [he, prod_const, card_erase_of_mem hj, card_erase_of_mem (mem_univ i)]
  simp [f, Ne.symm hij, Nat.sub_sub]

/-- A pair failure only needs a uniform bound after fixing its first seed.
The diagonal is excluded before summing over the ordered pairs. -/
theorem sample (conflict : Ω → Finset Ω) (hit : T → Finset Ω)
    (b c : ℕ) (hb : ∀ x, (conflict x).card ≤ b) (hc : ∀ t, (hit t).card ≤ c)
    (budget : r * r * (Fintype.card Ω * (Fintype.card Ω ^ (r - 2) * b)) +
      Fintype.card T * c ^ r < Fintype.card Ω ^ r) :
    ∃ a : Fin r → Ω, (∀ i j, i ≠ j → a j ∉ conflict (a i)) ∧
      ∀ t, ∃ i, a i ∉ hit t := by
  let n := Fintype.card Ω
  let bad := fun p : Fin r × Fin r =>
    if p.1 = p.2 then ∅ else univ.biUnion fun x => box p.1 p.2 x (conflict x)
  let cover := fun t => Fintype.piFinset fun _ : Fin r => hit t
  have hp : (univ.biUnion bad).card ≤ r * r * (n * (n ^ (r - 2) * b)) := by
    have eq : (univ : Finset (Fin r × Fin r)).card = r * r := by simp
    rw [← eq]
    apply union_bound
    intro p
    unfold bad
    split
    · simp
    next h =>
      change _ ≤ Fintype.card Ω * _
      rw [← card_univ]
      apply union_bound
      intro x
      rw [box_card _ _ h]
      exact Nat.mul_le_mul_left _ (hb x)
  have ht : (univ.biUnion cover).card ≤ Fintype.card T * c ^ r := by
    rw [← card_univ]
    apply union_bound
    intro t
    simp only [cover, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (hc t) _
  have hlt : ((univ.biUnion bad) ∪ (univ.biUnion cover)).card <
      (univ : Finset (Fin r → Ω)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add hp ht)) budget
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, ?_, ?_⟩
  · intro i j hij hf
    apply ha
    apply mem_union_left
    refine mem_biUnion.mpr ⟨(i,j), mem_univ _, ?_⟩
    simp only [bad, ite_eq_right hij]
    refine mem_biUnion.mpr ⟨a i, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro k
    by_cases hi : k = i
    · simp [hi]
    by_cases hj : k = j
    · simp [hj, Ne.symm hij, hf]
    simp [hi, hj]
  · intro t
    by_contra! h
    exact ha (mem_union_right _ (mem_biUnion.mpr
      ⟨t, mem_univ _, Fintype.mem_piFinset.mpr h⟩))

end Hoang.Lists
end

/-! ## Greedy -/
section
namespace Hoang.Lists
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

def extend (s : Finset (List V)) (next : List V → Finset V) : Finset (List V) :=
  s.biUnion fun l => (next l).image fun v => v :: l

theorem mem_extend {s : Finset (List V)} {next : List V → Finset V} {l : List V} :
    l ∈ extend s next ↔ ∃ t ∈ s, ∃ x ∈ next t, x :: t = l := by
  simp [extend]

theorem count_extend (s : Finset (List V)) (next : List V → Finset V)
    (lo hi : ℕ) (h : ∀ l ∈ s, lo ≤ (next l).card ∧ (next l).card ≤ hi) :
    s.card * lo ≤ (extend s next).card ∧ (extend s next).card ≤ s.card * hi := by
  induction s using Finset.induction_on with
  | empty => simp [extend]
  | @insert l s hl ih =>
    have hd : Disjoint ((next l).image fun v => v :: l) (extend s next) := by
      rw [disjoint_left]
      intro u hu hv
      obtain ⟨v, _, rfl⟩ := mem_image.mp hu
      obtain ⟨t, ht, w, _, he⟩ := mem_extend.mp hv
      exact hl ((List.cons.inj he).2 ▸ ht)
    have he : extend (insert l s) next =
        ((next l).image fun v => v :: l) ∪ extend s next := by
      simp only [extend, biUnion_insert]
    rw [he, card_union_of_disjoint hd, card_image_of_injective _ (by
      intro a b hab
      exact (List.cons.inj hab).1), card_insert_of_notMem hl, Nat.succ_mul, Nat.succ_mul]
    have a := h l (mem_insert_self _ _)
    have b := ih fun t ht => h t (mem_insert_of_mem ht)
    omega

/-- Histories are stored in reverse chronological order. -/
def level (next : List V → Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | n+1 => extend (level next n) next

def avoid (s : Finset (List V)) (T : Finset V) :=
  s.filter fun l => ∀ v ∈ l, v ∉ T

theorem avoid_step (next : List V → Finset V) (T : Finset V) (n : ℕ) :
    avoid (level next (n+1)) T =
      extend (avoid (level next n) T) (fun l => next l \ T) := by
  ext l
  cases l with
  | nil => simp [avoid, level, mem_extend]
  | cons x l =>
    simp [avoid, level, mem_extend, mem_sdiff]
    tauto

/-- Bounds at each depth may differ. In particular only the initial segment
needs a strict improvement for the cross-edge estimate. -/
theorem count_avoid (next : List V → Finset V) (T : Finset V)
    (lo hi : ℕ → ℕ) (q : ℕ)
    (h : ∀ n < q, ∀ l ∈ level next n,
      lo n ≤ (next l \ T).card ∧ (next l \ T).card ≤ hi n) :
    (∏ n ∈ range q, lo n) ≤ (avoid (level next q) T).card ∧
    (avoid (level next q) T).card ≤ ∏ n ∈ range q, hi n := by
  induction q with
  | zero =>
    have hz : avoid (level next 0) T = {[]} := by ext l; simp [avoid, level]; aesop
    rw [hz]; simp
  | succ q ih =>
    have a := ih fun n hn => h n (by omega)
    have b := count_extend (avoid (level next q) T) (fun l => next l \ T)
      (lo q) (hi q) (fun l hl => h q (by omega) l (mem_filter.mp hl).1)
    rw [avoid_step, prod_range_succ, prod_range_succ]
    exact ⟨(Nat.mul_le_mul_right _ a.1).trans b.1, b.2.trans (Nat.mul_le_mul_right _ a.2)⟩

variable [Fintype V] (F : SimpleGraph V)

def neighbors (l : List V) : Finset V :=
  univ.filter fun v => ∃ w ∈ l, F.Adj w v

abbrev Test (F : SimpleGraph V) :=
  {s : Finset V // (F.induce (s : Set V)).Colorable 2}


/-- Reduction to deterministic bounds on the menu of legal next vertices.
B bounds the count missing the neighbourhood of a completed row. C is
a lower bound on the count avoiding each two-colourable test. -/
theorem greedy_sample (next : List V → Finset V) (q r : ℕ)
    (B C : ℕ → ℕ)
    (cross : ∀ x ∈ level next q, ∀ n < q, ∀ l ∈ level next n,
      (next l \ neighbors F x).card ≤ B n)
    (small : ∀ t : Test F, ∀ n < q, ∀ l ∈ level next n,
      C n ≤ (next l \ t.val).card)
    (budget : let N := (level next q).card
              r * r * (N * (N ^ (r - 2) * ∏ i ∈ range q, B i)) +
                Fintype.card (Test F) * (N - ∏ i ∈ range q, C i) ^ r < N ^ r) :
    ∃ a : Fin r → List V, (∀ i, a i ∈ level next q) ∧
      (∀ i j, i ≠ j → ∃ w ∈ a i, ∃ v ∈ a j, F.Adj w v) ∧
      ∀ t : Test F, ∃ i, ∀ v ∈ a i, v ∉ t.val := by
  let S := level next q
  let misses := fun (t : Finset V) (l : List V) => ∀ v ∈ l, v ∉ t
  have eq (t : Finset V) : S.filter (misses t) = avoid (level next q) t := by
    ext l
    simp only [avoid, mem_filter, S, misses]
  let bad := fun x : ↥S => S.attach.filter fun y => misses (neighbors F x.val) y.val
  let hit := fun t : Test F => S.attach.filter fun y => ¬ misses t.val y.val
  have hb : ∀ x, (bad x).card ≤ ∏ i ∈ range q, B i := by
    intro x
    unfold bad
    rw [filter_attach (misses (neighbors F x.val)), card_map, card_attach, eq]
    exact (count_avoid next _ (fun _ => 0) B q fun n hn l hl =>
      ⟨Nat.zero_le _, cross _ x.property n hn l hl⟩).2
  have hc : ∀ t, (hit t).card ≤ S.card - ∏ i ∈ range q, C i := by
    intro t
    unfold hit
    rw [filter_attach (fun l => ¬ misses t.val l), card_map, card_attach]
    have h := (count_avoid next t.val C (fun _ => Fintype.card V) q fun n hn l hl =>
      ⟨small t n hn l hl, card_le_univ _⟩).1
    rw [← eq] at h
    have e := card_filter_add_card_filter_not (s := S) (misses t.val)
    omega
  obtain ⟨a, ha, ht⟩ := sample (r := r) bad hit _ _ hb hc (by
    rw [Fintype.card_coe]
    exact budget)
  refine ⟨fun i => (a i).val, fun i => (a i).property, ?_, ?_⟩
  · intro i j hij
    by_contra! hn
    apply ha i j hij
    refine mem_filter.mpr ⟨mem_attach _ _, ?_⟩
    intro v hv he
    obtain ⟨w, hw, hwv⟩ := (mem_filter.mp he).2
    exact hn w hw v hv hwv
  · intro t
    obtain ⟨i, hi⟩ := ht t
    exact ⟨i, by_contra fun h => hi (mem_filter.mpr ⟨mem_attach _ _, h⟩)⟩

end
end Hoang.Lists
end

/-! ## Menus -/
section
namespace Hoang.Lists
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (F : SimpleGraph V)

omit [Fintype V] in
/-- Use a fixed number of choices at each depth. This makes the uniform
law on leaves agree with successive uniform choices. -/
theorem level_size (next : List V → Finset V) (q : ℕ) (d : ℕ → ℕ)
    (h : ∀ n < q, ∀ l ∈ level next n, (next l).card = d n) :
    (level next q).card = ∏ i ∈ range q, d i := by
  induction q with
  | zero => simp [level]
  | succ q ih =>
    have e := count_extend (level next q) next (d q) (d q) fun l hl =>
      (h q (by omega) l hl) ▸ ⟨le_rfl, le_rfl⟩
    rw [level, prod_range_succ, ← ih (fun n hn => h n (by omega))]
    exact le_antisymm e.2 e.1

theorem menu_cross (s t : Finset V) (a b : ℕ)
    (hs : s.card = a) (ht : b ≤ t.card) :
    (s \ t).card ≤ min a (Fintype.card V - b) := by
  apply le_min
  · exact (card_le_card sdiff_subset).trans_eq hs
  · have e := card_le_univ ((s \ t) ∪ t)
    rw [card_union_of_disjoint sdiff_disjoint] at e
    omega

omit [Fintype V] in
theorem menu_small (s t : Finset V) (a b : ℕ)
    (hs : s.card = a) (ht : t.card ≤ b) : a - b ≤ (s \ t).card := by
  have e := card_sdiff_add_card_inter s t
  have i : (s ∩ t).card ≤ t.card := card_le_card inter_subset_right
  omega

def Gain (d : ℕ) (l : List V) (v : V) : Prop :=
  d ≤ (neighbors F [v] \ neighbors F l).card

theorem expansion (next : List V → Finset V) (q d : ℕ)
    (h : ∀ n < q, ∀ l ∈ level next n, ∀ v ∈ next l, Gain F d l v) :
    ∀ l ∈ level next q, q * d ≤ (neighbors F l).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    intro u hu
    obtain ⟨l, hl, v, hv, rfl⟩ := mem_extend.mp hu
    have a := ih (fun n hn => h n (by omega)) l hl
    have b := h q (by omega) l hl v hv
    unfold Gain at b
    have e : ((neighbors F [v] \ neighbors F l) ∪ neighbors F l) ⊆
        neighbors F (v :: l) := by
      intro w hw
      simp only [neighbors, mem_union, mem_sdiff, mem_filter, mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with ⟨⟨x,hx,hxw⟩,_⟩ | ⟨x,hx,hxw⟩
      · exact ⟨x, Or.inl hx, hxw⟩
      · exact ⟨x, Or.inr hx, hxw⟩
    have c := card_le_card e
    rw [card_union_of_disjoint sdiff_disjoint] at c
    rw [Nat.succ_mul]
    omega

/-- An ordered list is built from distinct, independent vertices. -/
def Ordered (l : List V) : Prop :=
  l.Pairwise (fun v w => v ≠ w ∧ ¬ F.Adj v w) ∧
  l.IsChain (fun v w => (∀ x, F.Adj v x → ¬ F.Adj x w) ∧ (∀ x y, F.Adj v x → F.Adj x y → ¬ F.Adj y w))

omit [Fintype V] in
theorem ordered_level (next : List V → Finset V) (q : ℕ)
    (h : ∀ n < q, ∀ l ∈ level next n, ∀ v ∈ next l,
      (∀ w ∈ l, v ≠ w ∧ ¬ F.Adj v w) ∧
      (∀ w t, l = w :: t → (∀ x, F.Adj v x → ¬ F.Adj x w) ∧ (∀ x y, F.Adj v x → F.Adj x y → ¬ F.Adj y w))) :
    ∀ l ∈ level next q, l.length = q ∧ Ordered F l := by
  induction q with
  | zero => simp [level, Ordered]
  | succ q ih =>
    intro u hu
    obtain ⟨l, hl, v, hv, rfl⟩ := mem_extend.mp hu
    obtain ⟨len, hp, hc⟩ := ih (fun n hn => h n (by omega)) l hl
    obtain ⟨ha,hb⟩ := h q (by omega) l hl v hv
    refine ⟨by simp [len], List.pairwise_cons.mpr ⟨ha,hp⟩, ?_⟩
    cases l with
    | nil => simp
    | cons w t => exact List.isChain_cons_cons.mpr ⟨hb w t rfl, hc⟩

end
end Hoang.Lists
end

/-! ## Choices -/
section
namespace Hoang.Lists
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (F : SimpleGraph V)

def near (v : V) := univ.filter (F.Adj v)
def grow (s : Finset V) := s.biUnion (near F)
def crowded (d : ℕ) (s : Finset V) :=
  univ.filter fun v => d ≤ (s.filter (F.Adj v)).card

theorem crowded_bound (d : ℕ) (hd : 0 < d)
    (hi : ∀ v, (near F v).card ≤ 16 * d) (s : Finset V) :
    (crowded F d s).card ≤ s.card * 16 := by
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_assoc]
  apply card_mul_le_card_mul F.Adj
  · intro v hv
    exact (mem_filter.mp hv).2
  · intro w _
    apply le_trans _ (hi w)
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hv).2).symm⟩

theorem grow_bound (a : ℕ) (hi : ∀ v, (near F v).card ≤ a) (s : Finset V) :
    (grow F s).card ≤ s.card * a := by
  induction s using Finset.induction_on with
  | empty => simp [grow]
  | @insert v s hv ih =>
    unfold grow at *
    rw [biUnion_insert, card_insert_of_notMem hv, Nat.succ_mul, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (hi v) ih)

def lastSet : List V → Finset V
  | [] => ∅
  | v :: _ => {v}

def forbidden (d : ℕ) (l : List V) :=
  l.toFinset ∪ grow F l.toFinset ∪ crowded F d (grow F l.toFinset) ∪
    grow F (grow F (lastSet l)) ∪ grow F (grow F (grow F (lastSet l)))

theorem forbidden_bound (d : ℕ) (hd : 0 < d)
    (hi : ∀ v, (near F v).card ≤ 16 * d) (l : List V) :
    (forbidden F d l).card ≤
      l.length + l.length * (16*d) + l.length * (16*d) * 16 +
        16*d * (16*d) + 16*d * (16*d) * (16*d) := by
  have hs : (lastSet l).card ≤ 1 := by cases l <;> simp [lastSet]
  have h₁ := (grow_bound F _ hi _).trans (Nat.mul_le_mul_right _ l.toFinset_card_le)
  have h₂ := (crowded_bound F d hd hi _).trans (Nat.mul_le_mul_right _ h₁)
  have h₃ := (grow_bound F _ hi _).trans (Nat.mul_le_mul_right _ hs)
  rw [one_mul] at h₃
  have h₄ := (grow_bound F _ hi _).trans (Nat.mul_le_mul_right _ h₃)
  have h₅ := (grow_bound F _ hi _).trans (Nat.mul_le_mul_right _ h₄)
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add l.toFinset_card_le h₁)) h₂)) h₄)) h₅)

theorem mem_grow (s : Finset V) (x y : V) (hx : x ∈ s) (h : F.Adj x y) :
    y ∈ grow F s :=
  mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem legal (d : ℕ) (l : List V) (v : V) (hv : v ∉ forbidden F d l) :
    (∀ w ∈ l, v ≠ w ∧ ¬ F.Adj v w) ∧
    (∀ w t, l = w :: t → (∀ x, F.Adj v x → ¬ F.Adj x w) ∧
      (∀ x y, F.Adj v x → F.Adj x y → ¬ F.Adj y w)) := by
  simp only [forbidden, mem_union, not_or] at hv
  constructor
  · intro w hw
    have h := List.mem_toFinset.mpr hw
    exact ⟨fun he => hv.1.1.1.1 (he.symm ▸ h),
      fun he => hv.1.1.1.2 (mem_grow F _ _ _ h he.symm)⟩
  · intro w t he
    have hw : w ∈ lastSet l := by simp [he, lastSet]
    constructor
    · intro x hx hxw
      exact hv.1.2 (mem_grow F _ _ _ (mem_grow F _ _ _ hw hxw.symm) hx.symm)
    · intro x y hx hxy hyw
      exact hv.2 (mem_grow F _ _ _ (mem_grow F _ _ _
        (mem_grow F _ _ _ hw hyw.symm) hxy.symm) hx.symm)

theorem gain_of_legal (d : ℕ) (lo : ∀ v, 2*d ≤ (near F v).card)
    (l : List V) (v : V) (hv : v ∉ forbidden F d l) : Gain F d l v := by
  simp only [forbidden, mem_union, not_or] at hv
  have hs : (grow F l.toFinset |>.filter (F.Adj v)).card < d := by
    by_contra! h
    exact hv.1.1.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : near F v ∩ neighbors F l =
      (grow F l.toFinset).filter (F.Adj v) := by
    ext w
    simp [near, neighbors, grow, and_comm]
  have ha := card_sdiff_add_card_inter (near F v) (neighbors F l)
  rw [he] at ha
  have hb := lo v
  have eq : neighbors F [v] = near F v := by ext w; simp [near, neighbors]
  unfold Gain
  rw [eq]
  omega

def trim (s : Finset V) (n : ℕ) : Finset V :=
  if h : n ≤ s.card then (exists_subset_card_eq h).choose else ∅

omit [Fintype V] in
theorem trim_sub (s : Finset V) (n : ℕ) : trim s n ⊆ s := by
  unfold trim
  split
  next h => exact (exists_subset_card_eq h).choose_spec.1
  next => exact empty_subset _

omit [Fintype V] in
theorem trim_size (s : Finset V) (n : ℕ) (h : n ≤ s.card) : (trim s n).card = n := by
  unfold trim
  rw [dite_eq_left h]
  exact (exists_subset_card_eq h).choose_spec.2

def choices (d : ℕ) (width : ℕ → ℕ) (l : List V) :=
  trim (univ \ forbidden F d l) (width l.length)

theorem allowed (d : ℕ) (width : ℕ → ℕ) (l : List V) (v : V)
    (hv : v ∈ choices F d width l) : v ∉ forbidden F d l :=
  (mem_sdiff.mp (trim_sub _ _ hv)).2

end
end Hoang.Lists
end

/-! ## Pilot -/
section
namespace Hoang.Lists
open Finset
open scoped Classical

variable {V : Type} [Fintype V] (F : SimpleGraph V)

/-- Integer bounds for successive list choices and the two final unions. -/
def Room (n d q : ℕ) (width : ℕ → ℕ) : Prop :=
  ∀ h < q, width h + (h + h * (16*d) + h * (16*d) * 16 +
    16*d * (16*d) + 16*d * (16*d) * (16*d)) ≤ n

def Budget (n tests d q r a : ℕ) (width : ℕ → ℕ) : Prop :=
  let N := ∏ i ∈ range q, width i
  let B := ∏ i ∈ range q, min (width i) (n - q*d)
  let C := ∏ i ∈ range q, (width i - a)
  r * r * (N * (N ^ (r - 2) * B)) + tests * (N - C) ^ r < N ^ r

theorem lists_of_bounds (d q r a : ℕ) (width : ℕ → ℕ)
    (hd : 0 < d) (lo : ∀ v, 2*d ≤ (near F v).card)
    (hi : ∀ v, (near F v).card ≤ 16*d)
    (small : ∀ t : Test F, t.val.card ≤ a)
    (room : Room (Fintype.card V) d q width)
    (budget : Budget (Fintype.card V) (Fintype.card (Test F)) d q r a width) :
    ∃ rows : Fin r → List V,
      (∀ i, (rows i).length = q ∧ Ordered F (rows i)) ∧
      (∀ i j, i ≠ j → ∃ w ∈ rows i, ∃ v ∈ rows j, F.Adj w v) ∧
      ∀ t : Test F, ∃ i, ∀ v ∈ rows i, v ∉ t.val := by
  let next := choices F d width
  have ord (m : ℕ) := ordered_level F next m fun _ _ l _ v hv =>
    legal F d l v (allowed F d width l v hv)
  have size : ∀ m < q, ∀ l ∈ level next m, (next l).card = width m := by
    intro m hm l hl
    have len := (ord m l hl).1
    have h := forbidden_bound F d hd hi l
    rw [len] at h
    have hr := room m hm
    unfold next choices
    rw [len]
    apply trim_size
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have large := expansion F next q d fun _ _ l _ v hv =>
    gain_of_legal F d lo l v (allowed F d width l v hv)
  obtain ⟨rows, hrows, hcross, hmiss⟩ := greedy_sample F next q r
    (fun i => min (width i) (Fintype.card V - q*d)) (fun i => width i - a)
    (fun x hx n hn l hl => menu_cross _ _ _ _ (size n hn l hl) (large x hx))
    (fun t n hn l hl => menu_small _ _ _ _ (size n hn l hl) (small t))
    (by rw [level_size next q width size]; exact budget)
  exact ⟨rows, fun i => ord q _ (hrows i), hcross, hmiss⟩


omit [Fintype V] in
theorem test_size (a : ℕ)
    (stable : ∀ s : Finset V, F.IsIndepSet (s : Set V) → s.card ≤ a)
    (t : Test F) : t.val.card ≤ 2 * a := by
  obtain ⟨c⟩ := t.property
  let R := fun x : ↥t.val => fun i : Fin 2 => c x = i
  have h : t.val.attach.card * 1 ≤ (univ : Finset (Fin 2)).card * a := by
    apply card_mul_le_card_mul R
    · intro x _
      apply card_pos.mpr
      exact ⟨c x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · intro i _
      let s := t.val.attach.bipartiteBelow R i
      have hi : F.IsIndepSet (↑(s.image Subtype.val) : Set V) := by
        rw [F.isIndepSet_iff]
        intro u hu v hv _ huv
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
        have hx' : c x = i := (mem_filter.mp hx).2
        have hy' : c y = i := (mem_filter.mp hy).2
        exact c.valid (v := x) (w := y) huv (hx'.trans hy'.symm)
      have h := stable _ hi
      rw [card_image_of_injective _ Subtype.val_injective] at h
      exact h
  simpa using h

theorem test_count : Fintype.card (Test F) ≤ 2 ^ Fintype.card V := by
  rw [← Fintype.card_finset]
  exact Fintype.card_subtype_le _

end Hoang.Lists
end

/-! ## Short -/
section
namespace Hoang.Binary

open Finset
variable {V : Type} [AddCommGroup V] [DecidableEq V]

/-- Exclude all short odd relations, including those with repetitions. -/
def Good (s : Finset V) : Prop :=
  ∀ l : List V, (∀ v ∈ l, v ∈ s) → l.length ≤ 5 → l.length % 2 = 1 → l.sum ≠ 0

omit [DecidableEq V] in
theorem good_empty : Good (∅ : Finset V) := by
  rintro (_|⟨v,l⟩) h _ hp
  · simp at hp
  · simpa using h v (by simp)

def sums (s : Finset V) : ℕ → Finset V
  | 0 => {0}
  | k+1 => ((insert 0 s) ×ˢ sums s k).image fun z => z.1 + z.2

theorem card_sums (s : Finset V) (k : ℕ) :
    (sums s k).card ≤ (s.card + 1)^k := by
  induction k with
  | zero => simp [sums]
  | succ k ih =>
    rw [sums, pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (card_insert_le _ _) ih

theorem mem_sums (s : Finset V) (k : ℕ) (l : List V)
    (h : ∀ v ∈ l, v ∈ s) (hl : l.length ≤ k) : l.sum ∈ sums s k := by
  induction k generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    simp [this, sums]
  | succ k ih =>
    rw [sums]
    cases l with
    | nil =>
      exact mem_image.mpr ⟨(0,0), mem_product.mpr
        ⟨mem_insert_self _ _, ih [] (by simp) (by simp)⟩, by simp⟩
    | cons v l =>
      simp only [List.length_cons] at hl
      exact mem_image.mpr ⟨(v,l.sum), mem_product.mpr
        ⟨mem_insert_of_mem (h v (by simp)), ih l
          (fun u hu => h u (List.mem_cons_of_mem _ hu)) (by omega)⟩, by simp⟩

theorem split_relation (two : ∀ v : V, v + v = 0) (s : Finset V) (x : V)
    (l : List V) (h : ∀ v ∈ l, v ∈ insert x s) :
    ∃ t : List V, (∀ v ∈ t, v ∈ s) ∧
      ((l.sum = t.sum ∧ t.length ≤ l.length ∧ t.length % 2 = l.length % 2) ∨
       (l.sum = x + t.sum ∧ t.length < l.length ∧ t.length % 2 ≠ l.length % 2)) := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons v l ih =>
    obtain ⟨t, ht, he⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.sum_cons, List.length_cons]
    rcases mem_insert.mp (h v (by simp)) with rfl | hv
    · refine ⟨t, ht, ?_⟩
      rcases he with ⟨he,_,_⟩ | ⟨he,_,_⟩
      · exact Or.inr ⟨by rw [he], by omega, by omega⟩
      · exact Or.inl ⟨by rw [he, ← add_assoc, two, zero_add], by omega, by omega⟩
    · refine ⟨v :: t, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact ht _ hw
      simp only [List.sum_cons, List.length_cons]
      rcases he with ⟨he,_,_⟩ | ⟨he,_,_⟩
      · exact Or.inl ⟨by rw [he], by omega, by omega⟩
      · exact Or.inr ⟨by rw [he, add_left_comm], by omega, by omega⟩

set_option exponentiation.threshold 1000 in
theorem extend_good (two : ∀ v : V, v + v = 0) (s : Finset V)
    (hg : Good s) (hs : s.card < 2^192) :
    ∃ E : Finset V, E.card ≤ 2^800 ∧ ∀ x ∉ E, x ∉ s ∧ Good (insert x s) := by
  refine ⟨sums s 4, (card_sums s 4).trans ?_, ?_⟩
  · exact (Nat.pow_le_pow_left (show s.card + 1 ≤ 2^192 from hs) 4).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide))
  intro x hx
  constructor
  · intro h
    exact hx (by simpa using mem_sums s 4 [x] (by simpa using h) (by simp))
  intro l hl hlen hp hz
  obtain ⟨t,ht,he⟩ := split_relation two s x l hl
  rcases he with ⟨he,_,_⟩ | ⟨he,_,_⟩
  · exact hg t ht (by omega) (by omega) (he.symm.trans hz)
  have heq : x = t.sum := by
    calc
      x = x + l.sum := by rw [hz, add_zero]
      _ = t.sum := by rw [he, ← add_assoc, two, zero_add]
  exact hx (heq.symm ▸ mem_sums s 4 t ht (by omega))

end Hoang.Binary
end

/-! ## System -/
section
namespace Hoang

/-- A triangle would also give a five-step closed walk by retracing an edge. -/
def NoFive {V : Type} (F : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d e⦄, F.Adj a b → F.Adj b c → F.Adj c d → F.Adj d e → F.Adj e a → False

theorem NoFive.triangle {V : Type} {F : SimpleGraph V} (h : NoFive F)
    {a b c : V} (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a) : False :=
  h hab hab.symm hab hbc hca

/-- The rows have p+1 entries, leaving p gaps for the auxiliary vertices. -/
structure System where
  V : Type
  finite : Fintype V
  F : SimpleGraph V
  short : NoFive F
  r : ℕ
  p : ℕ
  hr : 0 < r
  hp : 0 < p
  x : Fin r → Fin (p+1) → V
  stable : ∀ i j k, ¬ F.Adj (x i j) (x i k)
  far : ∀ i (j : Fin p) u v, F.Adj (x i j.castSucc) u → F.Adj u v → ¬ F.Adj v (x i j.succ)
  cross : ∀ i k, i ≠ k → ∃ j l, F.Adj (x i j) (x k l)
  miss : ∀ S : Set V, (F.induce S).Colorable 2 → ∃ i, ∀ j, x i j ∉ S

attribute [instance] System.finite

open Lists
theorem system_of_lists {V : Type} [Fintype V] (F : SimpleGraph V) (short : NoFive F)
    (q r : ℕ) (hq : 2 ≤ q) (hr : 0 < r) (rows : Fin r → List V)
    (ord : ∀ i, (rows i).length = q ∧ Ordered F (rows i))
    (cross : ∀ i j, i ≠ j → ∃ w ∈ rows i, ∃ v ∈ rows j, F.Adj w v)
    (miss : ∀ t : Test F, ∃ i, ∀ v ∈ rows i, v ∉ t.val) : Nonempty System := by
  classical
  cases q with
  | zero => omega
  | succ p =>
    have len (i) := (ord i).1
    let x := fun i (j : Fin (p+1)) => (rows i)[j.val]'(by rw [len]; exact j.isLt)
    have mem (i) (j : Fin (p+1)) : x i j ∈ rows i := List.getElem_mem _
    have occ (i) (v : V) (hv : v ∈ rows i) : ∃ j, x i j = v := by
      obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp hv
      exact ⟨⟨n, by rwa [← len i]⟩, he⟩
    refine ⟨⟨V, inferInstance, F, short, r, p, hr, by omega, x, ?_, ?_, ?_, ?_⟩⟩
    · intro i j k
      have a (s t : Fin (p+1)) (h : s < t) : ¬ F.Adj (x i s) (x i t) :=
        (List.pairwise_iff_getElem.mp (ord i).2.1 s.val t.val
          (by rw [len]; exact s.isLt) (by rw [len]; exact t.isLt) h).2
      rcases lt_trichotomy j k with h|rfl|h
      · exact a j k h
      · exact fun e => e.ne rfl
      · exact fun e => a k j h e.symm
    · intro i j
      exact (List.isChain_iff_getElem.mp (ord i).2.2 j.val
        (by rw [len]; exact Nat.succ_lt_succ j.isLt)).2
    · intro i k hik
      obtain ⟨w,hw,v,hv,h⟩ := cross i k hik
      obtain ⟨j,rfl⟩ := occ i w hw
      obtain ⟨l,rfl⟩ := occ k v hv
      exact ⟨j,l,h⟩
    · intro S hc
      have h : (F.induce (S.toFinset : Set V)).Colorable 2 := by
        rw [show (S.toFinset : Set V) = S by ext; simp]
        exact hc
      obtain ⟨i,hi⟩ := miss ⟨S.toFinset,h⟩
      exact ⟨i, fun j hj => hi _ (mem i j) (Set.mem_toFinset.mpr hj)⟩

end Hoang
end

/-! ## Characters -/
section
/-! Rational-valued Walsh characters on a binary vector space. -/

namespace Hoang.Binary

open Finset

abbrev Space (m : ℕ) := Fin m → ZMod 2

variable {m : ℕ}

theorem card_space (m : ℕ) : Fintype.card (Space m) = 2^m := by
  simp [Space, ZMod.card]

theorem double_zero (x : Space m) : x + x = 0 := by
  have h : ∀ b : ZMod 2, b + b = 0 := by decide
  funext i
  exact h (x i)

def sign (a x : Space m) : ℚ :=
  if ∑ i, a i * x i = 0 then 1 else -1

theorem sign_cases (a x : Space m) : sign a x = 1 ∨ sign a x = -1 := by
  unfold sign
  split <;> simp

theorem sign_comm (a x : Space m) : sign a x = sign x a := by
  simp [sign, mul_comm]

@[simp] theorem sign_zero (a : Space m) : sign a 0 = 1 := by
  simp [sign]

@[simp] theorem zero_sign (x : Space m) : sign 0 x = 1 := by
  simp [sign]

theorem sign_add (a x y : Space m) : sign a (x+y) = sign a x * sign a y := by
  have h : ∀ b c : ZMod 2, (if b+c = 0 then (1 : ℚ) else -1) =
      (if b = 0 then 1 else -1) * (if c = 0 then 1 else -1) := by
    intro b c
    have bits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    rcases bits b with rfl | rfl <;> rcases bits c with rfl | rfl <;> simp [two]
  simp only [sign, Pi.add_apply, mul_add, sum_add_distrib]
  exact h _ _

private theorem has_negative {a : Space m} (ha : a ≠ 0) :
    ∃ y : Space m, sign a y = -1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [sign, mul_ite, hi]

theorem sign_sum {a : Space m} (ha : a ≠ 0) : ∑ x : Space m, sign a x = 0 := by
  obtain ⟨y, hy⟩ := has_negative ha
  have h : (∑ x : Space m, sign a x) = ∑ x : Space m, -(sign a x) := by
    apply Fintype.sum_equiv (Equiv.addRight y)
    intro x
    change sign a x = -sign a (x+y)
    rw [sign_add, hy, mul_neg_one, neg_neg]
  rw [sum_neg_distrib] at h
  linarith

end Hoang.Binary
end

/-! ## CharactersHoffman -/
section
/-! A spectral bound for independent sets in a binary Cayley graph.
The proof expands sums of Walsh coefficients directly. -/

namespace Hoang.Binary

open Finset

variable {m : ℕ}

theorem orthogonal (x y : Space m) :
    (∑ a : Space m, sign a x * sign a y) = if x = y then (2 : ℚ)^m else 0 := by
  simp_rw [← sign_add, fun a => sign_comm a (x+y)]
  split
  next h =>
    rw [h, double_zero]
    simp
  next h =>
    apply sign_sum
    intro e
    apply h
    exact add_right_cancel (e.trans (double_zero y).symm)

private def coeff (A : Finset (Space m)) (a : Space m) := ∑ x ∈ A, sign a x

private theorem inversion (A : Finset (Space m)) (y : Space m) :
    (∑ a : Space m, coeff A a * sign a y) = if y ∈ A then (2 : ℚ)^m else 0 := by
  simp only [coeff, sum_mul]
  rw [sum_comm]
  simp_rw [orthogonal]
  simp

private theorem parseval (A : Finset (Space m)) :
    (∑ a : Space m, (coeff A a)^2) = (A.card : ℚ) * 2^m := by
  simp only [sq]
  calc
    _ = ∑ a : Space m, ∑ y ∈ A, coeff A a * sign a y := by
      simp only [← mul_sum]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp_rw [inversion]
      simp

private theorem shift (A : Finset (Space m)) (y : Space m)
    (h : ∀ x ∈ A, x + y ∉ A) :
    (∑ a : Space m, (coeff A a)^2 * sign a y) = 0 := by
  calc
    _ = ∑ a : Space m, ∑ x ∈ A, coeff A a * sign a (x+y) := by
      simp only [sign_add, ← mul_sum, ← sum_mul, sq, mul_assoc]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_eq_zero
      intro x hx
      rw [inversion, ite_eq_right (h x hx)]

private theorem no_edges (s A : Finset (Space m))
    (hind : ∀ x ∈ A, ∀ y ∈ s, x+y ∉ A) :
    (∑ a : Space m, (coeff A a)^2 * coeff s a) = 0 := by
  calc
    _ = ∑ a : Space m, ∑ y ∈ s, (coeff A a)^2 * sign a y := by
      simp only [← mul_sum]
      rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_eq_zero fun y hy => shift A y fun x hx => hind x hx y hy

/-- A lower bound on every nontrivial character sum bounds the cardinality
of any set avoiding all translates by the generators. -/
theorem hoffman (s A : Finset (Space m)) (B : ℕ)
    (hind : ∀ x ∈ A, ∀ y ∈ s, x+y ∉ A)
    (hs : ∀ a : Space m, a ≠ 0 → -(B : ℚ) ≤ ∑ x ∈ s, sign a x) :
    A.card * s.card ≤ 2^m * B := by
  by_cases he : A.card = 0
  · simp [he]
  have ha : (0 : ℚ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero he
  have hp : ∀ a : Space m, 0 ≤ coeff s a + B := by
    intro a
    by_cases h : a = 0
    · subst a
      simp [coeff]
      positivity
    · exact neg_le_iff_add_nonneg.mp (hs a h)
  have hl := single_le_sum (f := fun a => (coeff A a)^2 * (coeff s a + B))
    (fun a _ => mul_nonneg (sq_nonneg _) (hp a)) (mem_univ 0)
  simp only [mul_add, sum_add_distrib, ← sum_mul, no_edges s A hind, parseval, zero_add] at hl
  simp only [coeff, zero_sign, sum_const, nsmul_eq_mul, mul_one] at hl
  have hf : (A.card : ℚ) * s.card ≤ (2 : ℚ)^m * B := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = (A.card : ℚ)^2 * s.card := by ring
      _ ≤ (A.card : ℚ)^2 * s.card + (A.card : ℚ)^2 * B :=
        le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      _ ≤ _ := by simpa only [mul_assoc] using hl
  exact_mod_cast hf

end Hoang.Binary
end

/-! ## Arithmetic -/
section
namespace Hoang.Lists
open Finset

namespace Arithmetic

/-- Bernoulli estimates, in integer form so the sample space need not be normalized. -/
private theorem power_sandwich (k x d : ℕ) :
    x^k * (x+d) + k*d*x^k ≤ (x+d)^k * (x+d) ∧
    (x+d)^k * (x+d) ≤ x^k * (x+d) + k*d*(x+d)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right ((x+d)*d)
      (Nat.pow_le_pow_left (Nat.le_add_right x d) k)
    rw [pow_succ, pow_succ]
    constructor
    · calc
        _ ≤ (x^k * (x+d) + k*d*x^k) * (x+d) := by
          nlinarith only [Nat.zero_le (k*d*d*x^k), Nat.zero_le (d*d*x^k)]
        _ ≤ _ := Nat.mul_le_mul_right _ ih.1
    · calc
        _ ≤ (x^k * (x+d) + k*d*(x+d)^k) * (x+d) := Nat.mul_le_mul_right _ ih.2
        _ ≤ _ := by nlinarith only [h]

private theorem half_block (x d y k : ℕ) (he : x + d = y) (hy : 0 < y)
    (h : y ≤ k*d) : 2*x^k ≤ y^k := by
  have hh := (power_sandwich k x d).1
  rw [he] at hh
  apply Nat.le_of_mul_le_mul_right _ hy
  nlinarith only [hh, Nat.mul_le_mul_right (x^k) h]

private theorem keep_block (y d k : ℕ) (hy : 0 < y) (hd : d ≤ y)
    (h : 2*k*d ≤ y) : y^k ≤ 2*(y-d)^k := by
  have hh := (power_sandwich k (y-d) d).2
  rw [Nat.sub_add_cancel hd] at hh
  apply Nat.le_of_mul_le_mul_right _ hy
  nlinarith only [hh, Nat.mul_le_mul_right (y^k) h]

private theorem amplify (x y k g : ℕ) (h : 2*x^k ≤ y^k) :
    2^g*x^(k*g) ≤ y^(k*g) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h _

private theorem retain (x y k g : ℕ) (h : y^k ≤ 2*x^k) :
    y^(k*g) ≤ 2^g*x^(k*g) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h _

private theorem final_count (M B C tests r u g : ℕ)
    (hM : 0 < M) (hr : 2 ≤ r) (hC : C ≤ M)
    (hB : 4*r*r*B ≤ M) (hmiss : M ≤ 2^u*C)
    (hrg : r = 2^u*g) (ht : 4*tests ≤ 2^g) :
    r*r*(M*(M^(r-2)*B)) + tests*(M-C)^r < M^r := by
  have hfirst : 4*(r*r*(M*(M^(r-2)*B))) ≤ M^r := by
    calc
      _ = (M^(r-2)*M)*(4*r*r*B) := by ring
      _ ≤ (M^(r-2)*M)*M := Nat.mul_le_mul_left _ hB
      _ = M^r := by rw [← pow_succ, ← pow_succ, show r-2+1+1 = r by omega]
  have hm := amplify _ _ _ g (half_block _ C M _ (Nat.sub_add_cancel hC) hM hmiss)
  rw [← hrg] at hm
  have hsecond := (Nat.mul_le_mul_right ((M-C)^r) ht).trans hm
  rw [mul_assoc] at hsecond
  have hp : 0 < M^r := Nat.pow_pos hM
  omega

private def widths (e H L i : ℕ) := if i < e then H else L

private theorem split_product (e f H L : ℕ) (p : ℕ → ℕ) :
    (∏ i ∈ range (e+f), p (widths e H L i)) = (p H)^e*(p L)^f := by
  rw [prod_range_add]
  congr 1
  · calc
      _ = ∏ _i ∈ range e, p H := by
        apply prod_congr rfl
        intro i hi
        simp [widths, mem_range.mp hi]
      _ = _ := by rw [prod_const, card_range]
  · calc
      _ = ∏ _i ∈ range f, p L := by
        apply prod_congr rfl
        intro i _
        simp [widths]
      _ = _ := by rw [prod_const, card_range]

/-- Take e choices with a wide menu and f with a narrower one. Every k
early choices halve the cross failure rate. Each block of m choices retains
at least half the possible completions avoiding a fixed test. -/
private theorem two_phase (n tests d q r a e f H L k b m u v g : ℕ)
    (hH : 0 < H) (hL : 0 < L) (ha : a ≤ L) (hle : L ≤ H)
    (hgap : n-q*d ≤ H) (hcross : H ≤ k*(H-(n-q*d)))
    (hmiss : 2*m*a ≤ L)
    (hq : q = e+f) (hk : e = k*b) (hm : e = m*u) (hf : f = m*v)
    (hr : 2 ≤ r) (hbig : 4*r*r ≤ 2^b)
    (hrg : r = 2^(u+v)*g) (ht : 4*tests ≤ 2^g) :
    Budget n tests d q r a (widths e H L) := by
  have first : 2^b*(min H (n-q*d))^e ≤ H^e := by
    rw [min_eq_right hgap, hk]
    exact amplify _ _ _ _ (half_block _ _ _ _ (Nat.add_sub_of_le hgap) hH hcross)
  have early : H^e ≤ 2^u*(H-a)^e := by
    rw [hm]
    exact retain _ _ _ _ (keep_block _ _ _ hH (ha.trans hle) (hmiss.trans hle))
  have late : L^f ≤ 2^v*(L-a)^f := by
    rw [hf]
    exact retain _ _ _ _ (keep_block _ _ _ hL ha hmiss)
  unfold Budget
  dsimp only
  have I := split_product e f H L id
  simp only [id_eq] at I
  rw [hq] at *
  rw [I, split_product e f H L (fun w => min w (n-(e+f)*d)),
    split_product e f H L (fun w => w-a)]
  apply final_count _ _ _ _ _ _ _ (Nat.mul_pos (Nat.pow_pos hH) (Nat.pow_pos hL))
    hr _ _ _ hrg ht
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le ..) _)
      (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ hbig).trans first)
      (Nat.pow_le_pow_left (min_le_left ..) _)
  · rw [pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul early late


private def exc (d h : ℕ) := h + h * (16*d) + h * (16*d) * 16 +
    16*d * (16*d) + 16*d * (16*d) * (16*d)

private theorem exc_mono (d : ℕ) {x y : ℕ} (h : x ≤ y) : exc d x ≤ exc d y := by
  have a := Nat.mul_le_mul_right (16*d) h
  have b := Nat.mul_le_mul_right 16 a
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h a) b) _) _

private theorem two_room (n d q e H L : ℕ)
    (h₁ : H + exc d e ≤ n) (h₂ : L + exc d q ≤ n) : Room n d q (widths e H L) := by
  intro i hi
  unfold widths
  split
  next he => exact (Nat.add_le_add_left (exc_mono d he.le) H).trans h₁
  next => exact (Nat.add_le_add_left (exc_mono d hi.le) L).trans h₂

private theorem exp_cross (x b : ℕ) (h : 2+x+x ≤ b) : 4*2^x*2^x ≤ (2:ℕ)^b := by
  calc
    _ = 2^(2+x+x) := by rw [pow_add, pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

private theorem exp_size (n tests x : ℕ) (ht : tests ≤ 2^n)
    (h : 2+n ≤ 2^x) : 4*tests ≤ (2:ℕ)^(2^x : ℕ) := by
  calc
    _ ≤ 4*2^n := Nat.mul_le_mul_left _ ht
    _ = 2^(2+n) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

private theorem exp_split (x y z : ℕ) (h : x = y+z) :
    (2:ℕ)^x = 2^y*2^z := by rw [h, pow_add]

set_option exponentiation.threshold 1540 in
private theorem exp_large (x : ℕ) (h : 1537 ≤ x) : 2+2^1536 ≤ (2:ℕ)^x :=
  le_trans (show 2+2^1536 ≤ (2:ℕ)^1537 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) h)

private theorem exp_two (x : ℕ) (h : 1 ≤ x) : 2 ≤ (2:ℕ)^x :=
  Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) h

end Arithmetic
open Arithmetic

/-- Explicit menu sizes for the two-group construction. Only comparisons
of integers of at most a few thousand bits are evaluated directly. -/
theorem exists_width (tests : ℕ) (ht : tests ≤ 2^(2^1536 : ℕ)) :
    ∃ width : ℕ → ℕ, Room (2^1536) (2^189) (2^1296) width ∧
      Budget (2^1536) tests (2^189) (2^1296) (2^(2^1232 : ℕ)) (2^1457) width := by
  refine ⟨widths (2^1286) (2^1536-2^1484) (2^1535), ?_, ?_⟩
  · apply two_room <;> decide +kernel
  · refine two_phase _ _ _ _ _ _ _ (2^1296-2^1286) _ _
      (2^52) (2^1234) (2^77) (2^1209) (2^1219-2^1209)
      (2^(2^1232-2^1219 : ℕ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (exp_two _ ?_) (exp_cross _ _ ?_) (exp_split _ _ _ ?_)
      (exp_size _ _ _ ht (exp_large _ ?_)) <;> decide +kernel

end Hoang.Lists
end

/-! ## Cayley -/
section
namespace Hoang.Binary
open Finset Lists
variable {m : ℕ} {s : Finset (Space m)}

theorem nonzero (hg : Good s) : 0 ∉ s := by
  intro h
  exact hg [0] (by simpa using h) (by simp) (by simp) (by simp)

def cayley (hg : Good s) : SimpleGraph (Space m) where
  Adj x y := x + y ∈ s
  symm := ⟨by intro x y h; rwa [add_comm]⟩
  loopless := ⟨by intro x; rw [double_zero]; exact nonzero hg⟩

theorem cayley_short (hg : Good s) : NoFive (cayley hg) := by
  intro a b c d e ab bc cd de ea
  change a+b ∈ s at ab
  change b+c ∈ s at bc
  change c+d ∈ s at cd
  change d+e ∈ s at de
  change e+a ∈ s at ea
  apply hg [a+b,b+c,c+d,d+e,e+a] _ (by simp) (by simp)
  · simp only [List.sum_cons, List.sum_nil, add_zero]
    calc
      _ = (a+a) + (b+b) + (c+c) + (d+d) + (e+e) := by ac_rfl
      _ = 0 := by simp [double_zero]
  · simp [ab,bc,cd,de,ea]

theorem cayley_size (hg : Good s) (x : Space m) :
    (near (cayley hg) x).card = s.card := by
  classical
  have h : near (cayley hg) x = s.image (x + ·) := by
    ext y
    simp only [near, mem_filter, mem_univ, true_and, mem_image]
    change x+y ∈ s ↔ _
    constructor
    · intro hy
      exact ⟨x+y, hy, by rw [← add_assoc, double_zero, zero_add]⟩
    · rintro ⟨z,hz,rfl⟩
      rwa [← add_assoc, double_zero, zero_add]
  rw [h, card_image_of_injective _ (fun _ _ h => add_left_cancel h)]

set_option exponentiation.threshold 2000 in
theorem cayley_test {s : Finset (Space 1536)} (hg : Good s) (hs : s.card = 2^192)
    (hb : ∀ a : Space 1536, a ≠ 0 → -(2^112 : ℚ) ≤ ∑ x ∈ s, sign a x)
    (t : Test (cayley hg)) : t.val.card ≤ 2^1457 := by
  apply le_trans (test_size _ (2^1456) _ t)
  · rw [show (1457 : ℕ) = 1456+1 by rfl, pow_succ' _ 1456]
  intro A ha
  have hind : ∀ x ∈ A, ∀ y ∈ s, x+y ∉ A := by
    intro x hx y hy hxy
    have hadj : (cayley hg).Adj x (x+y) := by
      change x + (x+y) ∈ s
      rwa [← add_assoc, double_zero, zero_add]
    exact ((cayley hg).isIndepSet_iff.mp ha) hx hxy hadj.ne hadj
  have h := hoffman s A (2^112) hind (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb)
  rw [hs, ← pow_add] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^192 by exact Nat.pow_pos (by decide))
  rw [← pow_add]
  exact h

end Hoang.Binary

namespace Hoang.Binary
open Finset Lists
set_option exponentiation.threshold 2000 in
theorem system_of_generators (r : ℕ) (hr : 0 < r) {s : Finset (Space 1536)} (hg : Good s)
    (hs : s.card = 2^192)
    (hb : ∀ a : Space 1536, a ≠ 0 → -(2^112 : ℚ) ≤ ∑ x ∈ s, sign a x)
    (arith : ∀ tests : ℕ, tests ≤ 2^(2^1536 : ℕ) →
      ∃ width : ℕ → ℕ, Room (2^1536) (2^189) (2^1296) width ∧
        Budget (2^1536) tests (2^189) (2^1296) r (2^1457) width) :
    Nonempty Hoang.System := by
  let F := cayley hg
  have sz (v) : (near F v).card = 2^192 := (cayley_size hg v).trans hs
  have low (v) : 2*2^189 ≤ (near F v).card := by rw [sz]; decide +kernel
  have upper (v) : (near F v).card ≤ 16*2^189 := by rw [sz]; decide +kernel
  have ht := test_count F
  rw [card_space] at ht
  obtain ⟨w, room, budget⟩ := arith _ ht
  rw [← card_space 1536] at room budget
  obtain ⟨rows,ord,cross,miss⟩ := lists_of_bounds F _ _ _ _ w
    (by decide +kernel) low upper (cayley_test hg hs hb) room budget
  exact system_of_lists F (cayley_short hg) _ _ (by decide +kernel)
    hr rows ord cross miss

end Hoang.Binary
end

/-! ## GeneratorBridge -/
section
namespace Hoang.Binary
open Finset Lists
private theorem bp (m : ℕ) : 0 < (2 : ℕ)^m := Nat.pow_pos (by decide)
theorem generators_suffice {s : Finset (Space 1536)} (hg : Good s) (hs : s.card = 2^192)
    (hb : ∀ a : Space 1536, a ≠ 0 → -(2^112 : ℚ) ≤ ∑ x ∈ s, sign a x) :
    Nonempty Hoang.System :=
  system_of_generators (2^(2^1232 : ℕ)) (bp (2^1232)) hg hs hb exists_width

end Hoang.Binary
end

/-! ## BiasBound -/
section
/- A multiplicative potential for one binary character. The common loss factor
accounts both for pairs of opposite signs and for forbidden choices. -/
namespace Hoang.Binary.Balancing
open Finset

def eps : ℚ := 1 / 2^100

def loss : ℚ := 1 - eps^2

lemma loss_nonneg : 0 ≤ loss := by norm_num [loss, eps]

lemma loss_pow {m : ℕ} (hm : m ≤ 2^192) : 1/2 ≤ loss ^ m := by
  have h : -2 ≤ -(eps^2) := by norm_num [eps]
  have le : 1/2 ≤ 1 + (↑(2^192 : ℕ) : ℚ) * -(eps^2) := by norm_num [eps]
  have hb := le.trans (one_add_mul_le_pow h (2^192))
  rw [← sub_eq_add_neg] at hb
  exact hb.trans (pow_le_pow_of_le_one loss_nonneg (by norm_num [loss, eps]) hm)

lemma surplus_pow : (2 : ℚ) ^ 4096 ≤ (1+eps) ^ (2^112 : ℕ) := by
  have he : (2 : ℚ) ≤ (1+eps) ^ (2^100 : ℕ) := by
    apply le_trans _ (one_add_mul_le_pow (a := eps) (by norm_num [eps]) (2^100))
    norm_num [eps]
  rw [show (2^112 : ℕ) = (2^100) * 4096 by norm_num, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) he _

variable {V : Type}

def factor (x : ℚ) := 1 - eps * x

def weight (f : V → ℚ) (s : Finset V) := ∏ x ∈ s, factor (f x)

lemma factor_nonneg {x : ℚ} (hx : x = 1 ∨ x = -1) : 0 ≤ factor x := by
  rcases hx with rfl | rfl <;> norm_num [factor, eps]

lemma weight_nonneg (f : V → ℚ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (s : Finset V) : 0 ≤ weight f s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert x s hx ih =>
    unfold weight
    rw [prod_insert hx]
    exact mul_nonneg (factor_nonneg (hf x)) ih

lemma counts (f : V → ℚ) (hf : ∀ x, f x = 1 ∨ f x = -1) (s : Finset V) :
    ∃ p n : ℕ, p + n = s.card ∧ (∑ x ∈ s, f x) = (p : ℚ) - n ∧
      weight f s = (1-eps)^p * (1+eps)^n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp [weight]⟩
  | @insert x s hx ih =>
    obtain ⟨p, n, hc, hs, hw⟩ := ih
    have h : weight f (insert x s) = factor (f x) * weight f s := prod_insert hx
    rw [h, sum_insert hx, card_insert_of_notMem hx, hs, hw]
    rcases hf x with he | he
    · refine ⟨p+1, n, by omega, ?_, ?_⟩
      · rw [he, Nat.cast_add, Nat.cast_one]; ring
      · rw [he, pow_succ]; unfold factor; ring
    · refine ⟨p, n+1, by omega, ?_, ?_⟩
      · rw [he, Nat.cast_add, Nat.cast_one]; ring
      · rw [he, pow_succ]; unfold factor; ring

lemma bounded_character (f : V → ℚ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (s : Finset V) (hs : s.card ≤ 2^192) (hw : weight f s ≤ 2^1537) :
    -(2^112 : ℚ) ≤ ∑ x ∈ s, f x := by
  obtain ⟨p, n, hc, hsum, hweight⟩ := counts f hf s
  rw [hsum]
  by_contra! h
  have hn : p + 2^112 ≤ n := by
    have : (p : ℚ) + 2^112 ≤ n := by linarith
    exact_mod_cast this
  have low : 1/2 * (2 : ℚ)^4096 ≤ weight f s := by
    calc
      _ ≤ loss^p * (1+eps)^(2^112 : ℕ) :=
        mul_le_mul (loss_pow (by omega)) surplus_pow (by positivity)
          (pow_nonneg loss_nonneg _)
      _ = (1-eps)^p * (1+eps)^(p + 2^112) := by
        rw [show loss = (1-eps)*(1+eps) by unfold loss; ring,
          mul_pow, pow_add, mul_assoc]
      _ ≤ weight f s := by
        rw [hweight]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [eps]) hn)
          (pow_nonneg (by norm_num [eps]) _)
  have hlt : (2 : ℚ)^1537 < 1/2 * (2 : ℚ)^4096 := by
    have hh : (2 : ℚ)^1538 < 2^4096 := pow_lt_pow_right₀ (by norm_num) (by decide)
    rw [show 1538 = 1537+1 from rfl, pow_succ] at hh
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by norm_num : (0:ℚ) < 2)]
    exact hh
  exact hlt.not_ge (low.trans hw)

end Hoang.Binary.Balancing
end

/-! ## Bias -/
section
/-! Finite greedy small-bias construction. Only lower character bounds are needed.
The induction allows the forbidden set to depend on the whole current sample. -/
namespace Hoang.Binary
open Finset

namespace Balancing
variable {m : ℕ}

def potential (s : Finset (Space m)) : ℚ :=
  ∑ a ∈ univ.erase 0, weight (sign a) s

def trial (s : Finset (Space m)) (x : Space m) : ℚ :=
  ∑ a ∈ univ.erase 0, factor (sign a x) * weight (sign a) s

lemma trial_nonneg (s : Finset (Space m)) (x : Space m) : 0 ≤ trial s x :=
  sum_nonneg fun a _ => mul_nonneg (factor_nonneg (sign_cases a x))
    (weight_nonneg _ (sign_cases a) _)

lemma potential_nonneg (s : Finset (Space m)) : 0 ≤ potential s :=
  sum_nonneg fun a _ => weight_nonneg _ (sign_cases a) _

lemma trial_mean (s : Finset (Space m)) :
    ∑ x : Space m, trial s x = (2:ℚ)^m * potential s := by
  unfold trial potential
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_mul]
  unfold factor
  rw [sum_sub_distrib, ← mul_sum, sign_sum (mem_erase.mp ha).1, sum_const,
    card_univ, card_space, nsmul_eq_mul, Nat.cast_pow]
  simp

lemma trial_insert (s : Finset (Space m)) (x : Space m) (hx : x ∉ s) :
    potential (insert x s) = trial s x := by
  simp only [potential, trial, weight, prod_insert hx]

lemma available (E : Finset (Space 1536)) (hE : E.card ≤ 2^800) :
    (univ \ E).Nonempty ∧ loss * (2:ℚ)^1536 ≤ ↑(univ \ E : Finset _).card := by
  have he := card_sdiff_add_card_eq_card (subset_univ E)
  rw [card_univ, card_space] at he
  have ht : (2:ℕ)^800 < 2^1536 := pow_lt_pow_right₀ (by decide) (by decide)
  refine ⟨card_pos.mp (by omega), ?_⟩
  have e : (↑(univ \ E : Finset _).card : ℚ) + E.card = 2^1536 := by
    rw [← Nat.cast_add, he, Nat.cast_pow, Nat.cast_ofNat]
  have h : (↑E.card : ℚ) ≤ eps^2 * 2^1536 := by
    apply le_trans (show (↑E.card : ℚ) ≤ 2^800 by exact_mod_cast hE)
    rw [eps, div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),
      ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  rw [loss, sub_mul, one_mul, sub_le_iff_le_add]
  exact e.ge.trans (add_le_add_right h _)

lemma choose_trial (s E : Finset (Space m))
    (hne : (univ \ E).Nonempty) (hc : loss * (2:ℚ)^m ≤ ↑(univ \ E : Finset _).card) :
    ∃ x ∉ E, loss * trial s x ≤ potential s := by
  have ht : (∑ x ∈ univ \ E, loss * trial s x) ≤ ∑ _x ∈ univ \ E, potential s := by
    rw [← mul_sum, sum_const, nsmul_eq_mul]
    calc
      _ ≤ loss * ∑ x, trial s x :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => trial_nonneg s x) loss_nonneg
      _ ≤ _ := by
        rw [trial_mean, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (potential_nonneg _)
  obtain ⟨x,hx,hm⟩ := exists_le_of_sum_le hne ht
  exact ⟨x, (mem_sdiff.mp hx).2, hm⟩

lemma construct (Good : Finset (Space m) → Prop) (he : Good ∅)
    (hs : ∀ s, Good s → s.card < 2^192 →
      ∃ E : Finset (Space m), E.card ≤ 2^800 ∧ ∀ x ∉ E, x ∉ s ∧ Good (insert x s))
    (ha : ∀ E : Finset (Space m), E.card ≤ 2^800 →
      (univ \ E).Nonempty ∧ loss * (2:ℚ)^m ≤ ↑(univ \ E : Finset _).card)
    (k : ℕ) (hk : k ≤ 2^192) :
    ∃ s, Good s ∧ s.card = k ∧ loss^k * potential s ≤ (2:ℚ)^m := by
  induction k with
  | zero =>
    refine ⟨∅, he, rfl, ?_⟩
    simp only [potential, weight, prod_empty, pow_zero, one_mul, sum_const,
      nsmul_eq_mul, mul_one]
    have hc := card_le_univ (univ.erase (0 : Space m))
    rw [card_space] at hc
    exact_mod_cast hc
  | succ k ih =>
    obtain ⟨s, hg, hc, hp⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨E, he', hstep⟩ := hs s hg (hc ▸ hk)
    obtain ⟨hne,hc'⟩ := ha E he'
    obtain ⟨x, hx, ht⟩ := choose_trial s E hne hc'
    obtain ⟨hn,hg'⟩ := hstep x hx
    refine ⟨insert x s, hg', by rw [card_insert_of_notMem hn, hc], ?_⟩
    rw [pow_succ, mul_assoc, trial_insert s x hn]
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg loss_nonneg _)).trans hp

lemma finish (s : Finset (Space m)) (hm : m ≤ 1536) (hc : s.card = 2^192)
    (ht : loss^(2^192 : ℕ) * potential s ≤ (2:ℚ)^m) :
    ∀ a ≠ 0, -(2^112 : ℚ) ≤ ∑ x ∈ s, sign a x := by
  intro a ha
  apply bounded_character (sign a) (sign_cases a) s hc.le
  have hw : weight (sign a) s ≤ potential s :=
    single_le_sum (f := fun b => weight (sign b) s)
      (fun b _ => weight_nonneg _ (sign_cases b) _) (mem_erase.mpr ⟨ha, mem_univ _⟩)
  have hp : 1/2 * potential s ≤ (2:ℚ)^1536 :=
    (mul_le_mul_of_nonneg_right (loss_pow le_rfl) (potential_nonneg s)).trans
      (ht.trans (pow_le_pow_right₀ (by norm_num) hm))
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by norm_num : (0:ℚ) < 2),
    ← pow_succ] at hp
  exact hw.trans hp

end Balancing

open Balancing

theorem bias (Good : Finset (Space 1536) → Prop) (he : Good ∅)
    (hs : ∀ s, Good s → s.card < 2^192 →
      ∃ E : Finset (Space 1536), E.card ≤ 2^800 ∧ ∀ x ∉ E, x ∉ s ∧ Good (insert x s)) :
    ∃ s, Good s ∧ s.card = 2^192 ∧ ∀ a ≠ 0, -(2^112 : ℚ) ≤ ∑ x ∈ s, sign a x := by
  obtain ⟨s,hg,hc,hp⟩ := construct Good he hs available _ le_rfl
  exact ⟨s,hg,hc,finish s le_rfl hc hp⟩

end Hoang.Binary
end

/-! ## Existence -/
section
namespace Hoang

open Binary

/-- Existence of the ordered stable lists with the two-colour obstruction. -/
theorem exists_system : Nonempty Hoang.System := by
  obtain ⟨s, good, size, lower⟩ := bias Good good_empty (extend_good double_zero)
  exact generators_suffice good size lower

end Hoang
end

/-! ## Join -/
section
namespace Hoang
open SimpleGraph

structure Join {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) where
  C : Type
  finite : Fintype C
  K : SimpleGraph C
  i : G ↪g K
  j : H ↪g K
  cover : ∀ v, v ∈ Set.range i ∨ v ∈ Set.range j
  edges : ∀ ⦃u v⦄, K.Adj u v →
    (u ∈ Set.range i ∧ v ∈ Set.range i) ∨ (u ∈ Set.range j ∧ v ∈ Set.range j)
  cut : K.IsClique (Set.range i ∩ Set.range j)

attribute [instance] Join.finite

end Hoang
end

/-! ## JoinClique -/
section
namespace Hoang
open SimpleGraph

theorem clique_bound {A : Type} [Fintype A] (G : SimpleGraph A) (k : ℕ) :
    G.cliqueNum ≤ k ↔ ∀ s : Finset A, G.IsClique (s : Set A) → s.card ≤ k := by
  constructor
  · exact fun h _ hs => hs.card_le_cliqueNum.trans h
  · intro h
    obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
    exact hs.card_eq.symm.trans_le (h s hs.isClique)

theorem clique_le_of_range {A C : Type} [Fintype A]
    {G : SimpleGraph A} {K : SimpleGraph C} (e : G ↪g K)
    {s : Finset C} (hs : K.IsClique (s : Set C)) (hr : (s : Set C) ⊆ Set.range e) :
    s.card ≤ G.cliqueNum := by
  classical
  have h : G.IsClique (s.preimage e e.injective.injOn : Finset A) := by
    rw [Finset.coe_preimage]
    intro u hu v hv huv
    exact e.map_rel_iff.mp (hs hu hv (e.injective.ne huv))
  have h' := h.card_le_cliqueNum
  rw [Finset.card_preimage, Finset.filter_true_of_mem (fun _ hx => hr hx)] at h'
  exact h'

theorem Join.clique_side {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    (J : Join G H) {s : Set J.C} (hs : J.K.IsClique s) :
    s ⊆ Set.range J.i ∨ s ⊆ Set.range J.j := by
  by_cases h : s ⊆ Set.range J.i
  · exact Or.inl h
  right
  obtain ⟨x, hx, hi⟩ := Set.not_subset.mp h
  intro y hy
  by_cases he : x = y
  · subst y
    exact (J.cover x).resolve_left hi
  exact ((J.edges (hs hx hy he)).resolve_left fun p => hi p.1).2

theorem Join.bound {A B : Type} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B} (J : Join G H) {k : ℕ}
    (g : G.cliqueNum ≤ k) (h : H.cliqueNum ≤ k) : J.K.cliqueNum ≤ k := by
  apply (clique_bound J.K k).mpr
  intro s hs
  rcases J.clique_side hs with hi | hj
  · exact (clique_le_of_range J.i hs hi).trans g
  · exact (clique_le_of_range J.j hs hj).trans h

end Hoang
end

/-! ## Glue -/
section
namespace Hoang
open SimpleGraph

variable {A B C : Type}

/-- If the overlap in the first graph is a clique, adding the second
graph cannot create a new edge between vertices of the first one. -/
private lemma induced_side (G : SimpleGraph A) (H : SimpleGraph B)
    (i : A ↪ C) (j : B ↪ C) (hc : G.IsClique (i ⁻¹' Set.range j)) (x y : A)
    (h : (H.map j).Adj (i x) (i y)) : G.Adj x y := by
  obtain ⟨u,v,_,hu,hv⟩ := (map_adj j H _ _).mp h
  exact hc (show i x ∈ Set.range j from ⟨u,hu⟩)
    (show i y ∈ Set.range j from ⟨v,hv⟩) (fun he => h.ne (congrArg i he))

private lemma glue_images [Fintype C] (G : SimpleGraph A) (H : SimpleGraph B)
    (i : A ↪ C) (j : B ↪ C)
    (hcover : ∀ v, v ∈ Set.range i ∨ v ∈ Set.range j)
    (ci : G.IsClique (i ⁻¹' Set.range j)) (cj : H.IsClique (j ⁻¹' Set.range i))
    (s : Set B) (f : ↥s ↪ A) (he : ∀ x : ↥s, j x.val = i (f x)) :
    ∃ J : Join G H, ∀ x : ↥s, J.j x.val = J.i (f x) := by
  let K := G.map i ⊔ H.map j
  let ei : G ↪g K := RelEmbedding.mk i (by
    intro x y
    unfold K
    rw [sup_adj, map_adj_apply]
    exact or_iff_left_of_imp (induced_side G H i j ci x y))
  let ej : H ↪g K := RelEmbedding.mk j (by
    intro x y
    unfold K
    rw [sup_adj, map_adj_apply]
    exact or_iff_right_of_imp (induced_side H G j i cj x y))
  refine ⟨⟨C, inferInstance, K, ei, ej, hcover, ?_, ?_⟩, he⟩
  · intro u v h
    rcases (sup_adj _ _ _ _).mp h with h₁ | h₂
    · obtain ⟨x,y,_,hx,hy⟩ := (map_adj i G _ _).mp h₁
      exact Or.inl ⟨⟨x,hx⟩, ⟨y,hy⟩⟩
    · obtain ⟨x,y,_,hx,hy⟩ := (map_adj j H _ _).mp h₂
      exact Or.inr ⟨⟨x,hx⟩, ⟨y,hy⟩⟩
  · rintro _ ⟨⟨x,rfl⟩, hx⟩ _ ⟨⟨y,rfl⟩,hy⟩ hne
    apply ei.map_adj_iff.mpr
    exact ci (show x ∈ i ⁻¹' Set.range j from hx)
      (show y ∈ i ⁻¹' Set.range j from hy) (fun heq => hne (congrArg ei heq))

/-- Glue H to G by identifying precisely the vertices in the prescribed clique. -/
theorem glue [Fintype A] [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B)
    (s : Set B) (f : ↥s ↪ A) (hc : H.IsClique s)
    (hf : ∀ x y : ↥s, x ≠ y → G.Adj (f x) (f y)) :
    ∃ J : Join G H, ∀ x : ↥s, J.j x.val = J.i (f x) := by
  classical
  let i : A ↪ A ⊕ ↥(sᶜ : Set B) := Function.Embedding.inl
  let g : B → A ⊕ ↥(sᶜ : Set B) :=
    fun y => if hy : y ∈ s then Sum.inl (f ⟨y,hy⟩) else Sum.inr ⟨y,hy⟩
  have hinj : Function.Injective g := by
    intro x y h
    unfold g at h
    split at h <;> split at h
    · exact congrArg Subtype.val (f.injective (Sum.inl.inj h))
    · contradiction
    · contradiction
    · exact congrArg Subtype.val (Sum.inr.inj h)
  let j : B ↪ A ⊕ ↥(sᶜ : Set B) := ⟨g,hinj⟩
  have he (x : ↥s) : j x.val = i (f x) := by
    change g _ = Sum.inl _
    simp only [g, x.property, ↓reduceDIte]
  have outside (y : B) (hy : y ∉ s) : j y = Sum.inr ⟨y,hy⟩ := by
    change g _ = _
    simp [g, hy]
  have overlap {y : B} (h : j y ∈ Set.range i) : y ∈ s := by
    obtain ⟨x,hx⟩ := h
    by_contra hy
    rw [outside y hy] at hx
    cases hx
  apply glue_images G H i j _ _ _ s f he
  · rintro (x | y)
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨y.val, outside _ y.property⟩
  · rintro x ⟨u,hu⟩ y ⟨v,hv⟩ hne
    let a : ↥s := ⟨u,overlap ⟨x,hu.symm⟩⟩
    let b : ↥s := ⟨v,overlap ⟨y,hv.symm⟩⟩
    have ha := i.injective ((he a).symm.trans hu)
    have hb := i.injective ((he b).symm.trans hv)
    rw [← ha, ← hb] at hne ⊢
    exact hf a b (fun h => hne (congrArg f h))
  · intro x hx y hy hne
    exact hc (overlap hx) (overlap hy) hne

end Hoang
end

/-! ## JoinHole -/
section
namespace Hoang
open SimpleGraph

namespace Join

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}

private theorem forward {n : ℕ} (hn : 5 ≤ n) (P Q : Fin n → Prop)
    (edges : ∀ i j, (cycleGraph n).Adj i j → P i ∧ P j ∨ Q i ∧ Q j)
    (start : ∀ i, P i ∧ Q i → P ⟨0, by omega⟩)
    (middle : ∀ i : Fin n, 2 ≤ i.val → i.val + 1 < n → ¬ (P i ∧ Q i))
    (hp : P ⟨2, by omega⟩) : ∀ i, P i := by
  have step (i j : Fin n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val)
      (hi : P i) (hnq : ¬ (P i ∧ Q i)) : P j := by
    rcases edges i j (pathGraph_le_cycleGraph (pathGraph_adj.mpr h)) with a | b
    · exact a.2
    · exact (hnq ⟨hi, b.1⟩).elim
  have h₁ : P ⟨1, by omega⟩ :=
    step ⟨2, by omega⟩ _ (.inr rfl) hp (middle _ le_rfl (by simp; omega))
  rintro ⟨i,hi⟩
  match i with
  | 0 =>
    by_cases h : P ⟨1, by omega⟩ ∧ Q ⟨1, by omega⟩
    · exact start _ h
    · exact step _ _ (.inr rfl) h₁ h
  | 1 => exact h₁
  | k+2 =>
    induction k with
    | zero => exact hp
    | succ k ih =>
      have hk : k+2 < n := by omega
      exact step ⟨k+2, hk⟩ _ (.inl rfl) (ih hk)
        (middle _ (by simp) (by simp; omega))

private def rotate {n : ℕ} [NeZero n] (t : Fin n) : cycleGraph n ↪g cycleGraph n where
  toFun i := i + t
  inj' := fun _ _ h => add_right_cancel h
  map_rel_iff' := by
    intro i j
    change (cycleGraph n).Adj (i+t) (j+t) ↔ _
    simp only [cycleGraph_adj', add_sub_add_right_eq_sub]

private theorem lift_cycle {n : ℕ} {C : Type} {K : SimpleGraph C}
    (e : cycleGraph n ↪g K) (i : G ↪g K)
    (h : ∀ v, e v ∈ Set.range i) : Nonempty (cycleGraph n ↪g G) := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y hxy
    apply e.injective
    rw [← hf x, ← hf y, hxy]
  · intro x y
    change G.Adj (f x) (f y) ↔ _
    rw [← i.map_adj_iff, hf, hf, e.map_adj_iff]

/-- If the induced cycle meets the common clique, rotate it to start there.
Positions 2 through n−2 avoid the common clique, so the
cycle stays on one side. -/
theorem free (J : Join G H) (g : OddHoleFree G) (h : OddHoleFree H) :
    OddHoleFree J.K := by
  intro n hn ho
  let : NeZero n := ⟨by omega⟩
  constructor
  intro f
  let S := Set.range J.i ∩ Set.range J.j
  obtain ⟨t, ht⟩ : ∃ t : Fin n, ∀ i, f i ∈ S → f t ∈ S := by
    by_cases a : ∃ i, f i ∈ S
    · obtain ⟨i, hi⟩ := a
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun i hi => (a ⟨i, hi⟩).elim⟩
  let e : cycleGraph n ↪g J.K := (rotate t).trans f
  let P := fun i => e i ∈ Set.range J.i
  let Q := fun i => e i ∈ Set.range J.j
  have start (i) (hi : P i ∧ Q i) : P ⟨0, by omega⟩ ∧ Q ⟨0, by omega⟩ := by
    change f ((0 : Fin n) + t) ∈ S
    rw [zero_add]
    exact ht _ hi
  have middle (i : Fin n) (a : 2 ≤ i.val) (b : i.val + 1 < n) : ¬ (P i ∧ Q i) := by
    intro hi
    let z : Fin n := ⟨0, by omega⟩
    have hz : z.val = 0 := rfl
    have hzi : z < i := by omega
    have ne : e z ≠ e i := e.injective.ne (ne_of_lt hzi)
    have hadj := e.map_adj_iff.mp (J.cut (start i hi) hi ne)
    rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr hzi, Fin.sub_val_of_le hzi.le] at hadj
    omega
  have edges (i j) (a : (cycleGraph n).Adj i j) :
      P i ∧ P j ∨ Q i ∧ Q j := J.edges (e.map_adj_iff.mpr a)
  rcases J.cover (e ⟨2, by omega⟩) with hp | hq
  · have allP := forward hn P Q edges (fun i hi => (start i hi).1) middle hp
    exact (g n hn ho).false (lift_cycle e J.i allP).some
  · have allQ := forward hn Q P (fun i j a => (edges i j a).symm)
      (fun i hi => (start i hi.symm).2) (fun i a b hi => middle i a b hi.symm) hq
    exact (h n hn ho).false (lift_cycle e J.j allQ).some

end Join
end Hoang
end

/-! ## Stages -/
section
namespace Hoang
open SimpleGraph

structure Stage (k : ℕ) where
  V : Type
  finite : Fintype V
  G : SimpleGraph V
  free : OddHoleFree G
  bound : G.cliqueNum ≤ k

attribute [instance] Stage.finite
abbrev Frame {V : Type} (G : SimpleGraph V) (j : ℕ) := (⊤ : SimpleGraph (Fin j)) ↪g G
variable {k j : ℕ}

theorem frame_clique {V : Type} {G : SimpleGraph V} (a : Frame G j) :
    G.IsClique (Set.range a) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  exact a.map_adj_iff.mpr ((top_adj x y).mpr (fun e => h (congrArg a e)))

theorem step (A B : Stage k) (a : Frame A.G j) (b : Frame B.G j) :
    ∃ (C : Stage k) (i : A.G ↪g C.G) (u : B.G ↪g C.G), ∀ v, u (b v) = i (a v) := by
  let e := Equiv.ofInjective b b.injective
  let f := e.symm.toEmbedding.trans a.toEmbedding
  obtain ⟨J,hJ⟩ := glue A.G B.G _ f (frame_clique b) (fun x y h =>
    a.map_adj_iff.mpr ((top_adj _ _).mpr (e.symm.injective.ne h)))
  refine ⟨⟨J.C, J.finite, J.K, J.free A.free B.free, J.bound A.bound B.bound⟩, J.i, J.j, ?_⟩
  intro v
  have h := hJ (e v)
  change J.j (b v) = J.i (a (e.symm (e v))) at h
  rw [e.symm_apply_apply] at h
  exact h

/-- Attach along every labelled clique present before the step. -/
theorem iterate (A B : Stage k) (b : Frame B.G j)
    (s : Finset (Frame A.G j)) :
    ∃ (C : Stage k) (i : A.G ↪g C.G), ∀ a ∈ s,
      ∃ u : B.G ↪g C.G, ∀ v, u (b v) = i (a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, SimpleGraph.Embedding.refl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨D, i, hi⟩ := ih
    obtain ⟨C, f, u, hu⟩ := step D B (i.comp a) b
    refine ⟨C, f.comp i, ?_⟩
    intro a' ha'
    rcases Finset.mem_insert.mp ha' with rfl|ha'
    · exact ⟨u, hu⟩
    obtain ⟨u',hu'⟩ := hi a' ha'
    exact ⟨f.comp u', fun v => congrArg f (hu' v)⟩

theorem frame_le {V : Type} [Fintype V] {G : SimpleGraph V} (a : Frame G j) :
    j ≤ G.cliqueNum := by
  classical
  have h := (clique_bound G _).mp le_rfl (Finset.univ.image a) (by
    simpa using frame_clique a)
  rwa [Finset.card_image_of_injective _ a.injective, Finset.card_univ, Fintype.card_fin] at h

theorem frame_outside {V : Type} [Fintype V] {G : SimpleGraph V} (a : Frame G j)
    (S : Set V) (ha : ∀ v, a v ∈ S) : j ≤ (G.induce S).cliqueNum := by
  classical
  apply frame_le
  exact { toFun := fun v => ⟨a v, ha v⟩
          inj' := fun _ _ h => a.injective (congrArg Subtype.val h)
          map_rel_iff' := a.map_adj_iff }

end Hoang
end

/-! ## Row -/
section
namespace Hoang.System

variable (D : Hoang.System)
abbrev Col := Fin (D.p + 1) ⊕ Fin D.p
abbrev Vertex := Fin D.r × D.Col
abbrev Label := Fin D.r × Fin D.p
def entry (i : Fin D.r) (j : Fin (D.p+1)) : D.Vertex := (i,.inl j)
def label (z : D.Label) : D.Vertex := (z.1, .inr z.2)

def R : D.Vertex → D.Vertex → Prop
  | (i,.inl j), (k,.inl l) => D.F.Adj (D.x i j) (D.x k l)
  | (i,.inl j), (k,.inr l) => i = k ∧ (j = l.castSucc ∨ j = l.succ)
  | (k,.inr l), (i,.inl j) => i = k ∧ (j = l.castSucc ∨ j = l.succ)
  | (_, .inr _), (_, .inr _) => False

def H : SimpleGraph D.Vertex where
  Adj := D.R
  symm := ⟨by
    rintro ⟨i,j|j⟩ ⟨k,l|l⟩ h <;> simp only [R] at *
    · exact h.symm
    all_goals exact h⟩
  loopless := ⟨by rintro ⟨i,j|j⟩ <;> simp [R]⟩

abbrev J := D.Hᶜ
def m := D.r * D.p
def labels : Set D.Vertex := Set.range D.label
def full (s : Set D.Vertex) (i : Fin D.r) : Prop := ∀ j, D.entry i j ∈ s

theorem entry_adj (i k : Fin D.r) (j l : Fin (D.p+1)) :
    D.H.Adj (D.entry i j) (D.entry k l) ↔ D.F.Adj (D.x i j) (D.x k l) := Iff.rfl

theorem label_inj : Function.Injective D.label := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [label]

theorem labels_card : Fintype.card D.Label = D.m := by simp [Label, m]
end Hoang.System
end

/-! ## RowBound -/
section
namespace Hoang.System

variable (D : Hoang.System)

/-- Each entry on the left of the missing column uses the gap to its
right. Entries on the right use the gap to their left. -/
private def gap (z j : Fin (D.p + 1)) : Fin D.p :=
  if h : j < z then ⟨j.val, by omega⟩ else ⟨j.val - 1, by have := D.hp; omega⟩

private theorem gap_inj {z j k : Fin (D.p + 1)} (hj : j ≠ z) (hk : k ≠ z)
    (he : D.gap z j = D.gap z k) : j = k := by
  unfold gap at he
  split at he <;> split at he <;> simp only [Fin.mk.injEq] at he <;> omega

private theorem gap_adj (i : Fin D.r) {z j : Fin (D.p + 1)} (hj : j ≠ z) :
    D.H.Adj (D.entry i j) (D.label (i, D.gap z j)) := by
  refine ⟨rfl, ?_⟩
  change j = (D.gap z j).castSucc ∨ j = (D.gap z j).succ
  unfold gap
  split
  · exact Or.inl (Fin.ext rfl)
  · right
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private def assign (z : Fin D.r → Fin (D.p + 1)) : D.Vertex → D.Label
  | (i, .inl j) => (i, D.gap (z i) j)
  | (i, .inr j) => (i, j)

private theorem missing_bound (s : Finset D.Vertex) (hs : D.J.IsClique (s : Set D.Vertex))
    (hn : ¬ ∃ i, D.full (s : Set D.Vertex) i) : s.card ≤ D.m := by
  classical
  have hm (i) : ∃ j, D.entry i j ∉ s := by
    by_contra! h
    exact hn ⟨i,h⟩
  choose z hz using hm
  have hnz (i j) (h : D.entry i j ∈ s) : j ≠ z i :=
    fun e => hz i (e ▸ h)
  have bad {u v : D.Vertex} (hu : u ∈ s) (hv : v ∈ s) (e : D.H.Adj u v) : False :=
    (hs hu hv e.ne).2 e
  rw [← D.labels_card, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (D.assign z) (fun _ _ => Finset.mem_univ _)
  rintro ⟨i,j|j⟩ hj ⟨l,k|k⟩ hk he <;> simp only [assign, Prod.mk.injEq] at he
  · obtain ⟨rfl,he⟩ := he
    rw [D.gap_inj (hnz i j hj) (hnz i k hk) he]
  · obtain ⟨rfl,rfl⟩ := he
    exact (bad hj hk (D.gap_adj i (hnz i j hj))).elim
  · obtain ⟨rfl,he⟩ := he
    subst j
    exact (bad hk hj (D.gap_adj i (hnz i k hk))).elim
  · obtain ⟨rfl,rfl⟩ := he
    rfl

theorem row_bound (s : Finset D.Vertex) (hs : D.J.IsClique (s : Set D.Vertex)) :
    s.card ≤ D.m+1 ∧ (s.card = D.m+1 → ∃ i, D.full (s : Set D.Vertex) i) := by
  classical
  by_cases hf : ∃ i, D.full (s : Set D.Vertex) i
  · refine ⟨?_, fun _ => hf⟩
    obtain ⟨i,hi⟩ := hf
    let t := s.erase (D.entry i 0)
    have sub : t ⊆ s := Finset.erase_subset _ _
    have ht : D.J.IsClique (t : Set D.Vertex) :=
      fun _ hu _ hv hne => hs (sub hu) (sub hv) hne
    have hnf : ¬ ∃ k, D.full (t : Set D.Vertex) k := by
      rintro ⟨k,hk⟩
      by_cases he : i = k
      · subst k
        exact (Finset.notMem_erase _ _) (hk 0)
      obtain ⟨j,l,hjl⟩ := D.cross i k he
      have e := (D.entry_adj i k j l).mpr hjl
      exact (hs (hi j) (sub (hk l)) e.ne).2 e
    have h := D.missing_bound t ht hnf
    unfold t at h
    rw [Finset.card_erase_of_mem (show D.entry i 0 ∈ s from hi 0)] at h
    omega
  · have h := D.missing_bound s hs hf
    exact ⟨by omega, fun e => by omega⟩

theorem J_bound : D.J.cliqueNum ≤ D.m+1 :=
  (clique_bound D.J _).mpr fun s hs => (D.row_bound s hs).1

end Hoang.System
end

/-! ## RowShort -/
section
namespace Hoang.System

variable (D : Hoang.System)

/-- A closed walk of five steps cannot pass through a label. Its two
neighbours are entries in that row, and neither a three-step entry path
nor a detour through a second label can join them. -/
private theorem at_label {i : Fin D.r} {j : Fin D.p} {b c d e : D.Vertex}
    (ab : D.H.Adj (i, .inr j) b) (bc : D.H.Adj b c) (cd : D.H.Adj c d)
    (de : D.H.Adj d e) (ea : D.H.Adj e (i, .inr j)) : False := by
  obtain ⟨u, x|x⟩ := b
  case inr => exact ab
  obtain ⟨v, y|y⟩ := e
  case inr => exact ea
  simp only [H, R] at ab ea
  obtain ⟨rfl, hx⟩ := ab
  obtain ⟨rfl, hy⟩ := ea
  obtain ⟨k, z|z⟩ := c <;> obtain ⟨l, w|w⟩ := d <;> simp only [H, R] at bc cd de
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact D.short.triangle bc cd de
    · exact D.far _ _ _ _ bc cd de
    · exact D.far _ _ _ _ de.symm cd.symm bc.symm
    · exact D.short.triangle bc cd de
  · rw [cd.1, ← de.1] at bc
    exact D.stable _ _ _ bc
  · rw [cd.1, ← bc.1] at de
    exact D.stable _ _ _ de

theorem H_short : NoFive D.H := by
  intro a b c d e ab bc cd de ea
  obtain ⟨_, _|_⟩ := a
  case inr => exact D.at_label ab bc cd de ea
  obtain ⟨_, _|_⟩ := b
  case inr => exact D.at_label bc cd de ea ab
  obtain ⟨_, _|_⟩ := c
  case inr => exact D.at_label cd de ea ab bc
  obtain ⟨_, _|_⟩ := d
  case inr => exact D.at_label de ea ab bc cd
  obtain ⟨_, _|_⟩ := e
  case inr => exact D.at_label ea ab bc cd de
  simp only [H, R] at ab bc cd de ea
  exact D.short ab bc cd de ea

theorem no_short_walk {x : D.Vertex} (w : D.H.Walk x x) (h : w.length ≤ 5)
    (ho : Odd w.length) : False := by
  obtain ⟨k, hk⟩ := ho
  have eq := w.getVert_length.trans w.getVert_zero.symm
  have step (i : ℕ) (hi : i < w.length) := w.adj_getVert_succ hi
  rcases show w.length = 1 ∨ w.length = 3 ∨ w.length = 5 by omega with he|he|he
  · rw [he] at eq
    exact (step 0 (by omega)).ne eq.symm
  · rw [he] at eq
    have last := step 2 (by omega)
    rw [show 2+1 = 3 from rfl, eq] at last
    exact D.H_short.triangle (step 0 (by omega)) (step 1 (by omega)) last
  · rw [he] at eq
    have last := step 4 (by omega)
    rw [show 4+1 = 5 from rfl, eq] at last
    exact D.H_short (step 0 (by omega)) (step 1 (by omega))
      (step 2 (by omega)) (step 3 (by omega)) last

end Hoang.System
end

/-! ## RowWitness -/
section
namespace Hoang

open SimpleGraph

/-- Label an arbitrary clique by a complete graph. -/
def frameOf {V : Type} {G : SimpleGraph V} {j : ℕ} (f : Fin j → V)
    (h : ∀ x y, x ≠ y → G.Adj (f x) (f y)) : Frame G j where
  toFun := f
  inj' := by
    intro x y he
    by_contra hn
    exact (h x y hn).ne he
  map_rel_iff' := by
    intro a b
    rw [top_adj]
    exact ⟨fun e he => e.ne (congrArg f he), h a b⟩

namespace System
variable (D : Hoang.System)
open Finset

/-- Replace each retained label in row i by the entry just to its left. -/
def replace (i : Fin D.r) (z : D.Label) :=
  if z.1 = i then D.entry i z.2.castSucc else D.label z

def last (i : Fin D.r) := D.entry i (Fin.last D.p)

theorem replace_adj (i : Fin D.r) (z w : D.Label) (h : z ≠ w) :
    D.J.Adj (D.replace i z) (D.replace i w) := by
  rcases z with ⟨u,v⟩
  rcases w with ⟨x,y⟩
  simp only [replace, SimpleGraph.compl_adj]
  by_cases hu : u = i <;> by_cases hx : x = i
  · subst u x
    have hv : v ≠ y := fun e => h (by rw [e])
    simp [entry, H, R, hv, D.stable]
  · subst u
    simp [entry, label, H, R, hx, Ne.symm hx]
  · subst x
    simp [entry, label, H, R, hu, Ne.symm hu]
  · simp [label,H,R,hu,hx] at h ⊢
    exact h

theorem last_adj (i : Fin D.r) (z : D.Label) :
    D.J.Adj (D.last i) (D.replace i z) := by
  rcases z with ⟨u,v⟩
  by_cases hu : u = i
  · subst u
    have h : Fin.last D.p ≠ v.castSucc := Ne.symm (Fin.castSucc_ne_last v)
    simp [SimpleGraph.compl_adj, replace, last, entry, H, R, D.stable, h]
  · simp [SimpleGraph.compl_adj, replace, last, entry, label, H, R, hu, Ne.symm hu]

variable {j : ℕ}

def witness (i : Fin D.r) (b : Fin j ↪ D.Label) : Frame D.J (j+1) :=
  frameOf (Fin.cases (D.last i) (fun v => D.replace i (b v))) (by
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases
    · simp
    · intro; simpa using D.last_adj i _
    · intro; simpa using (D.last_adj i _).symm
    · simp only [Fin.cases_succ, ne_eq, Fin.succ_inj]
      exact fun h => D.replace_adj i _ _ (b.injective.ne h))

noncomputable def numbering : Fin D.m ↪ D.Label :=
  (Fintype.equivFinOfCardEq D.labels_card).symm.toEmbedding

theorem J_lower : D.m+1 ≤ D.J.cliqueNum :=
  frame_le (D.witness ⟨0,D.hr⟩ D.numbering)

end System
end Hoang
end

/-! ## Complement -/
section
namespace Hoang
open SimpleGraph

variable {V : Type} {F : SimpleGraph V}

theorem NoFive.no_cycle (h : NoFive F) (n : ℕ) (hn : 3 ≤ n) (ho : Odd n)
    (e : cycleGraph n ↪g F) : 7 ≤ n := by
  obtain ⟨k,hk⟩ := ho
  by_contra! hlt
  rcases show n = 3 ∨ n = 5 by omega with rfl | rfl
  · have edge (a b : Fin 3) (hab : (cycleGraph 3).Adj a b) : F.Adj (e a) (e b) :=
      e.map_adj_iff.mpr hab
    exact h.triangle (edge 0 1 (by decide)) (edge 1 2 (by decide)) (edge 2 0 (by decide))
  · have edge (a b : Fin 5) (hab : (cycleGraph 5).Adj a b) : F.Adj (e a) (e b) :=
      e.map_adj_iff.mpr hab
    exact h (edge 0 1 (by decide)) (edge 1 2 (by decide)) (edge 2 3 (by decide))
      (edge 3 4 (by decide)) (edge 4 0 (by decide))

private lemma skip {m : ℕ} (u v : Fin (m+2))
    (hu : u.val + 1 < v.val) (hv : v.val + 1 < m + 2) :
    ¬(cycleGraph (m+2)).Adj u v := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  simp only [Fin.ext_iff, Fin.val_add_one_of_lt' hv, Fin.val_add_one_of_lt' (show u.val + 1 < m+2 by omega)]
  omega

/-- An induced five-cycle in the complement gives a five-step walk by
taking every second vertex. Longer holes give a triangle at 0, 2, 4. -/
theorem NoFive.free (h : NoFive F) : OddHoleFree Fᶜ := by
  intro n hn _
  constructor
  intro e
  have chord (u v : Fin n) (hne : u ≠ v) (huv : ¬(cycleGraph n).Adj u v) :
      F.Adj (e u) (e v) := by
    by_contra hf
    exact huv (e.map_adj_iff.mp ((compl_adj F _ _).mpr ⟨e.injective.ne hne, hf⟩))
  by_cases he : n = 5
  · subst n
    exact h (chord 0 2 (by decide) (by decide)) (chord 2 4 (by decide) (by decide))
      (chord 4 1 (by decide) (by decide)) (chord 1 3 (by decide) (by decide))
      (chord 3 0 (by decide) (by decide))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  let a : Fin (m+2) := ⟨0, by omega⟩
  let b : Fin (m+2) := ⟨2, by omega⟩
  let c : Fin (m+2) := ⟨4, by omega⟩
  exact h.triangle
    (chord a b (by simp [a,b]) (skip _ _ (by simp [a,b]) (by simp [b]; omega)))
    (chord b c (by simp [b,c]) (skip _ _ (by simp [b,c]) (by simp [c]; omega)))
    (chord a c (by simp [a,c]) (skip _ _ (by simp [a,c]) (by simp [c]; omega))).symm

end Hoang
end

/-! ## RowResult -/
section
namespace Hoang.System

variable (D : Hoang.System)

theorem alpha : D.H.indepNum = D.m + 1 := by
  rw [← SimpleGraph.cliqueNum_compl]
  exact le_antisymm D.J_bound D.J_lower

theorem maximum_full (s : Finset D.Vertex) (hs : D.H.IsMaximumIndepSet s) :
    ∃ i, D.full (s : Set D.Vertex) i := by
  have h : D.J.IsClique (s : Set D.Vertex) := by simpa [J] using hs.isIndepSet
  exact (D.row_bound s h).2 ((D.H.maximumIndepSet_card_eq_indepNum s hs).trans D.alpha)

theorem J_free : OddHoleFree D.J := D.H_short.free

end Hoang.System
end

/-! ## Reduction -/
section
namespace Hoang

theorem target_of_strong (h : StrongTarget) : Target := by
  obtain ⟨V, inst, G, hfree, ⟨x,y,hxy⟩, hbad⟩ := h
  refine ⟨V, inst, G, hfree, fun hd => hbad ?_⟩
  obtain ⟨P, _, hp, hlt⟩ := hd Set.univ ⟨⟨x, trivial⟩, ⟨y, trivial⟩, hxy⟩
  exact ⟨P, hp, hlt.trans_le (G.cliqueNum_induce_le _)⟩

end Hoang
end

/-! ## Admissible -/
section
namespace Hoang
open SimpleGraph

/-- Only this consequence of perfection is needed by the attachment argument. -/
def Admissible {A : Type} (G : SimpleGraph A) (P : Set A) : Prop :=
  ∀ {V : Type} [Fintype V] (F : SimpleGraph V), NoFive F →
    ∀ e : Fᶜ ↪g G, (∀ v, e v ∈ P) → F.Colorable 2

theorem Admissible.pull {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    {P : Set B} (h : Admissible H P) (i : G ↪g H) : Admissible G (i ⁻¹' P) := by
  intro V _ F hs e he
  exact h F hs (i.comp e) he

theorem Admissible.empty {A : Type} (G : SimpleGraph A) : Admissible G ∅ := by
  intro V _ F _ e he
  have : IsEmpty V := ⟨fun x => he x⟩
  exact ⟨{ toFun := isEmptyElim, map_rel' := by intro x; exact isEmptyElim x }⟩

def Forces (k j : ℕ) : Prop :=
  ∃ (B : Stage k) (b : Frame B.G j), ∀ P : Set B.V, Admissible B.G P →
    (∀ x, b x ∉ P) → ∃ d : Frame B.G (j+1), ∀ y, d y ∉ P

end Hoang
end

/-! ## AntiClique -/
section
namespace Hoang
open SimpleGraph Finset

/-- Each member of a clique of the complement excludes its successor on
the cycle. The even positions up to 2l−2 attain the resulting bound. -/
theorem anti_clique (l : ℕ) (hl : 3 ≤ l) : (cycleGraph (2*l+1))ᶜ.cliqueNum = l := by
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := (cycleGraph (2*l+1))ᶜ.exists_isNClique_cliqueNum
    let shift := fun i : Fin (2*l+1) => i + 1
    have inj : Function.Injective shift := fun _ _ h => add_right_cancel h
    have dis : Disjoint s (s.image shift) := by
      rw [Finset.disjoint_left]
      intro j hj h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have ha : (cycleGraph (2*l+1)).Adj i (shift i) := by
        apply cycleGraph_adj'.mpr
        right
        rw [show shift i - i = 1 by simp [shift], Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      exact ((compl_adj _ _ _).mp (hs hi hj ha.ne)).2 ha
    have h := card_le_univ (s ∪ s.image shift)
    rw [card_union_of_disjoint dis, card_image_of_injective _ inj, hcard, Fintype.card_fin] at h
    omega
  · let even := fun i : Fin l => (⟨2*i.val, by omega⟩ : Fin (2*l+1))
    have inj : Function.Injective even := by
      intro i j h
      have hv : 2*i.val = 2*j.val := congrArg Fin.val h
      omega
    have sep (i j : Fin l) : (even i - even j).val ≠ 1 := by
      rcases le_or_gt (even j) (even i) with h|h
      · rw [Fin.sub_val_of_le h]
        change 2*i.val - 2*j.val ≠ 1
        omega
      · rw [Fin.coe_sub_iff_lt.mpr h]
        change 2*l+1 + 2*i.val - 2*j.val ≠ 1
        omega
    have hc : (cycleGraph (2*l+1))ᶜ.IsClique (↑(univ.image even) : Set _) := by
      intro x hx y hy ne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      exact (compl_adj _ _ _).mpr ⟨ne, fun h => (cycleGraph_adj'.mp h).elim
        (sep i j) (sep j i)⟩
    have h := hc.card_le_cliqueNum
    rw [card_image_of_injective _ inj, card_fin] at h
    exact h

end Hoang
end

/-! ## AntiColor -/
section
namespace Hoang
open SimpleGraph Finset
open scoped ENat

private theorem one_step {n : ℕ} {x y : Fin n} (h : (x-y).val = 1) :
    x.val = y.val + 1 ∨ (x.val = 0 ∧ y.val+1 = n) := by
  rcases le_or_gt y x with hxy | hxy
  · rw [Fin.sub_val_of_le hxy] at h
    omega
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem cyclic_step {n : ℕ} {x y : Fin n} (h : (cycleGraph n).Adj x y) :
    x.val = y.val + 1 ∨ (x.val = 0 ∧ y.val+1 = n) ∨
    y.val = x.val + 1 ∨ (y.val = 0 ∧ x.val+1 = n) := by
  rcases cycleGraph_adj'.mp h with h|h
  · have := one_step h
    omega
  · exact Or.inr (Or.inr (one_step h))

private theorem two_per_color {n k : ℕ} (hn : 4 ≤ n)
    (c : (cycleGraph n)ᶜ.Coloring (Fin k)) (i : Fin k) :
    (univ.filter fun x => c x = i).card ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp h
  have step (u v : Fin n) (hu : c u = i) (hv : c v = i) (hne : u ≠ v) :
      (cycleGraph n).Adj u v := by
    by_contra hbad
    exact c.valid (v := u) (w := v) ⟨hne, hbad⟩ (hu.trans hv.symm)
  have a := cyclic_step (step x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy)
  have b := cyclic_step (step x z (mem_filter.mp hx).2 (mem_filter.mp hz).2 hxz)
  have d := cyclic_step (step y z (mem_filter.mp hy).2 (mem_filter.mp hz).2 hyz)
  omega

/-- A color class in the complement is a clique in the original cycle,
so l colors have room for at most 2l vertices. -/
theorem anti_color (l : ℕ) (hl : 3 ≤ l) :
    ((l+1 : ℕ) : ℕ∞) ≤ (cycleGraph (2*l+1))ᶜ.chromaticNumber := by
  rw [Nat.cast_add, Nat.cast_one]
  refine le_of_not_gt fun h => ?_
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one h)
  have count (t : Finset (Fin l)) :
      (∑ i ∈ t, (univ.filter fun x => c x = i).card) ≤ 2 * t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have hm := two_per_color (by omega) c i
      omega
  have total := count univ
  rw [sum_card_fiberwise_eq_card_filter] at total
  simp at total

end Hoang
end

/-! ## Forcing -/
section
namespace Hoang
open SimpleGraph

/-- Before seeing the admissible set, attach a copy at every possible
frame. The induction hypothesis then selects the relevant copy. -/
theorem force_all (k : ℕ) (hk : 0 < k) (steps : ∀ j < k, Forces k j)
    (n : ℕ) (hn : n ≤ k) :
    ∃ A : Stage k, ∀ P : Set A.V, Admissible A.G P →
      ∃ a : Frame A.G n, ∀ v, a v ∉ P := by
  classical
  induction n with
  | zero =>
    obtain ⟨B, b, _⟩ := steps 0 hk
    exact ⟨B, fun _ _ => ⟨b, fun v => Fin.elim0 v⟩⟩
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨B, b, hB⟩ := steps n hn
    obtain ⟨C, i, hi⟩ := iterate A B b Finset.univ
    refine ⟨C, ?_⟩
    intro P hp
    obtain ⟨a, ha⟩ := hA (i ⁻¹' P) (hp.pull i)
    obtain ⟨u, hu⟩ := hi a (Finset.mem_univ a)
    have hb : ∀ x, b x ∉ u ⁻¹' P := by
      intro x
      change u (b x) ∉ P
      rw [hu]
      exact ha x
    obtain ⟨d, hd⟩ := hB (u ⁻¹' P) (hp.pull u) hb
    exact ⟨u.comp d, hd⟩

theorem strong_of_forces (k : ℕ) (hk : 2 ≤ k) (steps : ∀ j < k, Forces k j)
    (hperf : ∀ {A : Type} [Fintype A] (G : SimpleGraph A) (P : Set A),
      IsPerfect (G.induce P) → Admissible G P) : StrongTarget := by
  obtain ⟨A, hA⟩ := force_all k (by omega) steps k le_rfl
  refine ⟨A.V, A.finite, A.G, A.free, ?_, ?_⟩
  · obtain ⟨a, _⟩ := hA ∅ (Admissible.empty A.G)
    let x : Fin k := ⟨0, by omega⟩
    let y : Fin k := ⟨1, by omega⟩
    have hxy : x ≠ y := by
      intro e
      exact Nat.zero_ne_one (congrArg Fin.val e)
    exact ⟨a x, a y, a.map_adj_iff.mpr ((top_adj x y).mpr hxy)⟩
  · rintro ⟨P, hp, hlt⟩
    obtain ⟨a, ha⟩ := hA P (hperf A.G P hp)
    have h := frame_outside a (Set.univ \ P) (fun v => ⟨trivial, ha v⟩)
    exact hlt.not_ge (A.bound.trans h)

end Hoang
end

/-! ## OddCycle -/
section
/-! Shortest odd closed walks are induced cycles. -/
namespace Hoang
open SimpleGraph

variable {V : Type}

private theorem odd_closed (G : SimpleGraph V) (h : ¬ G.Colorable 2) :
    ∃ v : V, ∃ p : G.Walk v v, Odd p.length := by
  classical
  have rep (c : G.ConnectedComponent) : ∃ x, G.connectedComponentMk x = c := by
    induction c using ConnectedComponent.ind with
    | h x => exact ⟨x, rfl⟩
  choose r hr using rep
  let root := fun x => r (G.connectedComponentMk x)
  let p := fun x => Classical.choice (show G.Reachable (root x) x from
    ConnectedComponent.exact (hr _))
  let c := fun x => (⟨(p x).length % 2, by omega⟩ : Fin 2)
  by_contra hn
  apply h
  refine ⟨Coloring.mk c ?_⟩
  intro x y hxy he
  have er : root y = root x :=
    congrArg r (ConnectedComponent.connectedComponentMk_eq_of_adj hxy.symm)
  let q := (p x).append (Walk.cons hxy ((p y).reverse.copy rfl er))
  apply hn
  refine ⟨root x, q, ?_⟩
  have he' : (p x).length % 2 = (p y).length % 2 := congrArg Fin.val he
  simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy,
    Walk.length_reverse, Nat.odd_iff]
  omega

variable {G : SimpleGraph V} {v : V} {p : G.Walk v v}

/-- The two arcs between distinct positions have opposite parity. A path shorter
than both arcs would form a shorter odd closed walk with one of them. -/
private theorem arc_bound (hp : Odd p.length)
    (hmin : ∀ u (q : G.Walk u u), Odd q.length → p.length ≤ q.length)
    (i j : Fin p.length) (hij : i.val < j.val)
    (q : G.Walk (p.getVert i.val) (p.getVert j.val)) :
    j.val - i.val ≤ q.length ∨ p.length - j.val + i.val ≤ q.length := by
  have e : (p.take j.val).getVert i.val = p.getVert i.val := by
    rw [Walk.take_getVert, inf_eq_right.mpr hij.le]
  let a := (((p.take j.val).drop i.val).copy e rfl).append q.reverse
  let b := ((p.drop j.val).append (p.take i.val)).append q
  have la : a.length = j.val - i.val + q.length := by
    simp only [a, Walk.length_append, Walk.length_copy, Walk.drop_length,
      Walk.take_length, inf_eq_left.mpr j.isLt.le, Walk.length_reverse]
  have lb : b.length = p.length - j.val + i.val + q.length := by
    simp only [b, Walk.length_append, Walk.drop_length, Walk.take_length,
      inf_eq_left.mpr i.isLt.le]
  rw [Nat.odd_iff] at hp
  have ha := hmin _ a
  have hb := hmin _ b
  rw [Nat.odd_iff] at ha hb
  omega

private theorem arc_adj (hp : Odd p.length)
    (hmin : ∀ u (q : G.Walk u u), Odd q.length → p.length ≤ q.length)
    (i j : Fin p.length) (hij : i.val < j.val) :
    G.Adj (p.getVert i.val) (p.getVert j.val) ↔ (cycleGraph p.length).Adj i j := by
  rw [cycleGraph_adj', Fin.coe_sub_iff_le.mpr (show i ≤ j from hij.le), Fin.val_sub,
    Nat.mod_eq_of_lt (show p.length - j.val + i.val < p.length by omega)]
  constructor
  · intro h
    have hb := arc_bound hp hmin i j hij h.toWalk
    rw [Adj.length_toWalk] at hb
    omega
  · rintro (h | h)
    · have he : j.val + 1 = p.length := by omega
      have hadj := p.adj_getVert_succ j.isLt
      rw [he, Walk.getVert_length] at hadj
      rw [show i.val = 0 by omega, Walk.getVert_zero]
      exact hadj.symm
    · rw [show j.val = i.val + 1 by omega]
      exact p.adj_getVert_succ i.isLt

private theorem shortest_embedding (hp : Odd p.length)
    (hmin : ∀ u (q : G.Walk u u), Odd q.length → p.length ≤ q.length) :
    Nonempty (cycleGraph p.length ↪g G) := by
  let f := fun i : Fin p.length => p.getVert i.val
  have hne (i j : Fin p.length) (hij : i.val < j.val) : f i ≠ f j := by
    intro he
    have hb := arc_bound hp hmin i j hij (Walk.nil.copy rfl he)
    rw [Walk.length_copy, Walk.length_nil] at hb
    omega
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact (hne i j hij he).elim
    · exact Fin.ext hij
    · exact (hne j i hij he.symm).elim
  refine ⟨RelEmbedding.mk ⟨f, hinj⟩ ?_⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph p.length).Adj i j
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact arc_adj hp hmin i j hij
  · simp [Fin.ext hij]
  · rw [adj_comm, (cycleGraph p.length).adj_comm]
    exact arc_adj hp hmin j i hij

theorem odd_cycle (G : SimpleGraph V) (h : ¬ G.Colorable 2) :
    ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (cycleGraph n ↪g G) := by
  classical
  have hex : ∃ n : ℕ, Odd n ∧ ∃ u, ∃ q : G.Walk u u, q.length = n := by
    obtain ⟨u,q,hq⟩ := odd_closed G h
    exact ⟨q.length, hq, u, q, rfl⟩
  obtain ⟨hn,u,q,hq⟩ := Nat.find_spec hex
  have ho : Odd q.length := hq.symm ▸ hn
  have hmin (w) (p : G.Walk w w) (hp : Odd p.length) : q.length ≤ p.length := by
    rw [hq]
    exact Nat.find_min' hex ⟨hp, w, p, rfl⟩
  refine ⟨q.length, ?_, ho, shortest_embedding ho hmin⟩
  have hne : q.length ≠ 1 := fun he => (Walk.adj_of_length_eq_one he).ne rfl
  rw [Nat.odd_iff] at ho
  omega

end Hoang
end

/-! ## Perfect -/
section
namespace Hoang
open SimpleGraph
open scoped ENat

/-- An induced copy inside a perfect graph inherits the chromatic upper
bound by restricting to its image. -/
private theorem perfect_bound {A B : Type} [Fintype B]
    {G : SimpleGraph A} {F : SimpleGraph B} (hp : IsPerfect G) (e : F ↪g G) :
    F.chromaticNumber ≤ F.cliqueNum := by
  classical
  let i := e.isoInduceRange
  have bound := chromaticNumber_mono_of_hom i.toHom
  rw [hp (Set.range e)] at bound
  apply bound.trans
  rw [Nat.cast_le]
  apply (clique_bound _ _).mpr
  intro s hs
  exact clique_le_of_range i.toEmbedding hs (fun v _ => i.surjective v)

/-- If a two-colouring failed, an induced odd cycle in the witness would
place an odd antihole inside the perfect graph. -/
theorem perfect_admissible
    (oddCycle : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), ¬ G.Colorable 2 →
      ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (cycleGraph n ↪g G))
    {A : Type} [Fintype A] (G : SimpleGraph A) (P : Set A)
    (hp : IsPerfect (G.induce P)) : Admissible G P := by
  intro V _ F hF e he
  by_contra hc
  obtain ⟨n, hn, ho, ⟨f⟩⟩ := oddCycle F hc
  have hn' := hF.no_cycle n hn ho f
  obtain ⟨l, rfl⟩ := ho
  have hl : 3 ≤ l := by omega
  let i : Fᶜ ↪g G.induce P :=
    ⟨⟨fun v => ⟨e v, he v⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩,
      fun {_ _} => e.map_adj_iff⟩
  have h := perfect_bound hp (i.comp (SimpleGraph.Embedding.complEquiv f))
  rw [anti_clique l hl] at h
  have bad := (anti_color l hl).trans h
  rw [Nat.cast_le] at bad
  omega

end Hoang
end

/-! ## Prescription -/
section
namespace Hoang
open SimpleGraph

/-- The definition of admissibility tests only vertices of P. -/
theorem admissible_extend {V : Type} {G : SimpleGraph V} {S : Set V} {P : Set S}
    (h : Admissible (G.induce S) P) : Admissible G (Subtype.val '' P) := by
  intro W inst F short e he
  choose f hf eq using he
  let i : Fᶜ ↪g G.induce S :=
    { toFun := f
      inj' := by
        intro u v huv
        apply e.injective
        rw [← eq u, ← eq v, huv]
      map_rel_iff' := by
        intro u v
        change G.Adj (f u).val (f v).val ↔ _
        rw [eq, eq]
        exact e.map_adj_iff }
  exact h F short i hf

namespace System
variable (D : Hoang.System)

/-- Project the selected entries to their original vertices. Pick one
occurrence of each original to obtain an induced embedding. -/
theorem row_miss (P : Set D.Vertex) (hp : Admissible D.J P) :
    ∃ i, ∀ j, D.entry i j ∉ P := by
  classical
  let S : Set D.V := {v | ∃ i j, D.x i j = v ∧ D.entry i j ∈ P}
  have h (v : S) : ∃ i j, D.x i j = v.val ∧ D.entry i j ∈ P := v.property
  choose i j he hm using h
  let f := fun v : S => D.entry (i v) (j v)
  have inj : Function.Injective f := by
    intro u v huv
    have h1 : i u = i v := congrArg Prod.fst huv
    have h2 : j u = j v := Sum.inl.inj (congrArg Prod.snd huv)
    apply Subtype.ext
    rw [← he u, ← he v, h1, h2]
  let e : (D.F.induce S)ᶜ ↪g D.J :=
    { toFun := f
      inj' := inj
      map_rel_iff' := by
        intro u v
        change D.Hᶜ.Adj (f u) (f v) ↔ _
        rw [compl_adj, compl_adj, ne_eq, inj.eq_iff]
        change (_ ∧ ¬ D.F.Adj (D.x (i u) (j u)) (D.x (i v) (j v))) ↔ _
        rw [he, he]
        rfl }
  have hs : NoFive (D.F.induce S) := by
    intro a b c d g hab hbc hcd hdg hga
    exact D.short (a := a.val) (b := b.val) (c := c.val) (d := d.val) (e := g.val)
      hab hbc hcd hdg hga
  obtain ⟨r,hr⟩ := D.miss S (hp _ hs e hm)
  exact ⟨r, fun c hc => hr c ⟨r,c,rfl,hc⟩⟩

end System
end Hoang
end

/-! ## Piece -/
section
namespace Hoang
open SimpleGraph

theorem OddHoleFree.induced {V : Type} {G : SimpleGraph V} (h : OddHoleFree G)
    (S : Set V) : OddHoleFree (G.induce S) := by
  intro n hn ho
  exact ⟨fun e => (h n hn ho).false ((SimpleGraph.Embedding.induce S).comp e)⟩

namespace System
variable (D : Hoang.System)

/-- Retain exactly j labels. All entries remain. -/
theorem forces (j : ℕ) (hj : j < D.m+1) : Forces (D.m+1) j := by
  classical
  let b : Fin j ↪ D.Label := (Fin.castLEEmb (Nat.le_of_lt_succ hj)).trans D.numbering
  let S : Set D.Vertex := {v | (∃ i l, D.entry i l = v) ∨ ∃ t, D.label (b t) = v}
  let B : Stage (D.m+1) := ⟨S, inferInstance, D.J.induce S, D.J_free.induced S,
    (D.J.cliqueNum_induce_le S).trans D.J_bound⟩
  let f : Fin j → S := fun v => ⟨D.label (b v), Or.inr ⟨v,rfl⟩⟩
  have hf (x y : Fin j) (hne : x ≠ y) : (D.J.induce S).Adj (f x) (f y) := by
    change D.Hᶜ.Adj (D.label (b x)) (D.label (b y))
    exact ⟨D.label_inj.ne (b.injective.ne hne), fun h => h⟩
  refine ⟨B, frameOf f hf, ?_⟩
  intro P hp ha
  change Admissible (D.J.induce S) P at hp
  let T : Set D.Vertex := Subtype.val '' (show Set S from P)
  obtain ⟨i,hi⟩ := D.row_miss T (admissible_extend hp)
  have ht (x) : D.label (b x) ∉ T := by
    rintro ⟨v,hv,he⟩
    have hv' : v = f x := Subtype.ext he
    subst v
    exact ha x hv
  let w := D.witness i b
  have good (v : Fin (j+1)) : w v ∈ S ∧ w v ∉ T := by
    cases v using Fin.cases with
    | zero =>
      exact ⟨Or.inl ⟨i, Fin.last D.p, rfl⟩, hi _⟩
    | succ v =>
      change D.replace i (b v) ∈ S ∧ D.replace i (b v) ∉ T
      unfold replace
      split
      · exact ⟨Or.inl ⟨i,_,rfl⟩, hi _⟩
      · exact ⟨Or.inr ⟨v,rfl⟩, ht v⟩
  let d : Frame (D.J.induce S) (j+1) :=
    { toFun := fun v => ⟨w v, (good v).1⟩
      inj' := fun _ _ h => w.injective (congrArg Subtype.val h)
      map_rel_iff' := w.map_adj_iff }
  exact ⟨d, fun v hv => (good v).2 ⟨d v,hv,rfl⟩⟩

end System
end Hoang
end
