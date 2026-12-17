module
public import TreeSwitch.Budget

@[expose] public section
namespace TreeSwitch.Cut
open Finset Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {p : V → V}

lemma mass_split (L : Finset ℝ) (P Q R : ℝ → Prop)
    (h : ∀ l ∈ L, P l ↔ Q l ∨ R l) (d : ∀ l ∈ L, Q l → ¬R l) :
    mass L P = mass L Q + mass L R := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  by_cases a : Q l
  · simp [h l hl,a,d l hl a]
  simp [h l hl,a]

lemma mass_mono (L : Finset ℝ) {P Q : ℝ → Prop} (h : ∀ l, P l → Q l) :
    mass L P ≤ mass L Q := by
  refine sum_le_sum fun l _ => ?_
  by_cases a : P l
  · simp [a,h l a]
  by_cases b : Q l <;> simp [a,b,sq_nonneg]

omit [DecidableEq V] [Fintype V] in
lemma mass_many (L : Finset ℝ) (J : Finset V) (P : ℝ → Prop) (Q : V → ℝ → Prop)
    (n : ℕ) (h : ∀ l ∈ L, P l → n ≤ (J.filter fun j => Q j l).card) :
    n * mass L P ≤ ∑ j ∈ J, mass L (Q j) := by
  rw [mass_sum L J (fun l j => Q j l)]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  by_cases a : P l
  · rw [ite_eq_left_iff.mpr (fun hn => (hn a).elim), mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h l hl a)) (sq_nonneg _)
  simp [a, mul_nonneg (sq_nonneg l) (Nat.cast_nonneg (α := ℝ) _)]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V) (x : ℝ → V → ℝ)

def active (i : V) (l : ℝ) := x l i ≠ 0
def parentOn (i : V) (l : ℝ) := G.Adj i (p i) ∧ active x (p i) l
def old (i : V) (l : ℝ) := x l i = 0 ∧ parentOn G p x i l
def fresh (i : V) (l : ℝ) := inactiveRow G (x l) i ∧ ¬parentOn G p x i l
def inherited (i j : V) (l : ℝ) := old G p x i l ∧ active x j l
def born (i j : V) (l : ℝ) := fresh G p x i l ∧ active x j l

variable {G p x}
lemma Rooted.child_active (h : Rooted G r p) {l : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x l = l • x l) {i : V} (hi : old G p x i l) :
    ∃ j ∈ children G p i, inherited G p x i j l := by
  obtain ⟨j,hj,e,a⟩ := another G hx hi.1 hi.2.1 hi.2.2
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj,(h.orient i j hj).resolve_left e.symm⟩,hi,a⟩

lemma Rooted.two_active (h : Rooted G r p) {l : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x l = l • x l) {i : V} (hi : fresh G p x i l) :
    2 ≤ ((children G p i).filter fun j => born G p x i j l).card := by
  have mem (j : V) (hj : G.Adj i j) (a : x l j ≠ 0) :
      j ∈ (children G p i).filter fun k => born G p x i k l := by
    have e : p i ≠ j := fun eq => hi.2 (by rw [parentOn,eq]; exact ⟨hj,a⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj,(h.orient i j hj).resolve_left e⟩,hi,a⟩
  obtain ⟨j,hj,a⟩ := hi.1.2
  obtain ⟨k,hk,e,b⟩ := another G hx hi.1.1 hj a
  exact one_lt_card.mpr ⟨k,mem k hk b,j,mem j hj a,e⟩

lemma Rooted.charge (h : Rooted G r p) (L : Finset ℝ) (x : ℝ → V → ℝ)
    (hx : ∀ l ∈ L, G.adjMatrix ℝ *ᵥ x l = l • x l) :
    mass L (active x r) ^ 2 + (∑ i, (2 * mass L (active x i) * mass L (fresh G p x i) +
      ∑ j ∈ children G p i, (2 * mass L (inherited G p x i j) * mass L (born G p x i j) +
        mass L (born G p x i j) ^ 2))) ≤
      ∑ i, 8 * mass L (active x i) * (children G p i).card := by
  obtain ⟨u,hu⟩ := h.costs L x hx
  have act (i : V) : mass L (active x i) = startAt G p L x i + capAt G p L x i := by
    apply mass_split <;> simp only [active,start] <;> tauto
  have ina (i : V) : inactiveAt G L x i = mass L (old G p x i) + mass L (fresh G p x i) := by
    apply mass_split
    · intro l _
      constructor
      · intro a
        by_cases e : parentOn G p x i l
        · exact .inl ⟨a.1,e⟩
        exact .inr ⟨a,e⟩
      rintro (e|e)
      · exact ⟨e.1,p i,e.2⟩
      exact e.1
    exact fun _ _ a b => b.2 a.2
  refine h.potential (fun i => mass L (active x i)) (fun i => mass L (old G p x i))
    (fun i => mass L (fresh G p x i)) (fun i => startAt G p L x i + u i) u
    (fun i j => mass L (inherited G p x i j)) (fun i j => mass L (born G p x i j))
    ?_ (fun _ => mass_nn _ _) (fun _ => mass_nn _ _) (fun _ => mass_nn _ _)
    (fun i => (hu i).1) ?_ ?_ ?_ ?_ ?_
  · have a : capAt G p L x r = 0 := by simp [capAt,mass,h.fixed]
    constructor
    · simp [mass,old,parentOn,h.fixed]
    rw [act]
    linarith [(hu r).1,(hu r).2.1]
  · intro i
    rw [act]
    exact add_le_add le_rfl (hu i).2.1
  · intro i
    rw [← ina]
    exact (hu i).2.2
  · intro i j hj
    obtain ⟨a,e⟩ := (mem_filter.mp hj).2
    have s : startAt G p L x j =
        mass L (inherited G p x i j) + mass L (born G p x i j) := by
      apply mass_split
      · intro l _
        simp only [start,e,a.symm,true_and,not_not,inherited,born,old,fresh,inactiveRow,active]
        have ex : x l j ≠ 0 → ∃ k, G.Adj i k ∧ x l k ≠ 0 := fun n => ⟨j,a,n⟩
        tauto
      exact fun _ _ v w => w.1.2 v.1.2
    refine ⟨mass_mono _ (fun _ v => v.1), mass_nn _ _, ?_, by rw [s]⟩
    rw [← s, act j, add_assoc, add_comm (startAt _ _ _ _ _)]
    congr 1
    apply Eq.symm
    apply mass_split <;> simp only [old,parentOn,active,e,a.symm,true_and] <;> tauto
  · intro i
    have e := mass_many L (children G p i) (old G p x i) (inherited G p x i) 1
      fun l hl a => card_pos.mpr (by
        obtain ⟨j,hj,b⟩ := h.child_active (hx l hl) a
        exact ⟨j,mem_filter.mpr ⟨hj,b⟩⟩)
    simpa using e
  intro i
  simpa using mass_many L (children G p i) (fresh G p x i) (born G p x i) 2
    (fun l hl => h.two_active (hx l hl))
end TreeSwitch.Cut
