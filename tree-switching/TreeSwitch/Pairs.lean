module
public import TreeSwitch.Labels

@[expose] public section
namespace TreeSwitch.Cut
open Finset Matrix
open scoped Classical
noncomputable section
abbrev Rel := ℝ → ℝ → Prop
def weight (L : Finset ℝ) (P : Rel) :=
  ∑ l ∈ L, ∑ m ∈ L, if P l m then l^2 * m^2 else 0

def rect (A B : ℝ → Prop) : Rel := fun l m => A l ∧ B m
def either (P Q : Rel) : Rel := fun l m => P l m ∨ Q l m
def collect {V : Type*} (J : Finset V) (P : V → Rel) : Rel :=
  fun l m => ∃ i ∈ J, P i l m

lemma weight_rect (L : Finset ℝ) (A B : ℝ → Prop) :
    weight L (rect A B) = mass L A * mass L B := by
  unfold weight mass rect
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases a : A l <;> by_cases b : B m <;> simp [a,b]

lemma weight_mono (L : Finset ℝ) {P Q : Rel} (h : ∀ l m, P l m → Q l m) :
    weight L P ≤ weight L Q := by
  refine sum_le_sum fun l _ => sum_le_sum fun m _ => ?_
  have n := mul_nonneg (sq_nonneg l) (sq_nonneg m)
  by_cases a : P l m
  · simp [a,h l m a]
  by_cases b : Q l m <;> simp [a,b,n]

lemma weight_or (L : Finset ℝ) (P Q : Rel) :
    weight L (either P Q) ≤ weight L P + weight L Q := by
  unfold weight either
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have n := mul_nonneg (sq_nonneg l) (sq_nonneg m)
  by_cases a : P l m <;> by_cases b : Q l m <;> simp [a,b,n]

lemma weight_collect {V : Type*} (L : Finset ℝ) (J : Finset V) (P : V → Rel) :
    weight L (collect J P) ≤ ∑ i ∈ J, weight L (P i) := by
  induction J using Finset.induction_on with
  | empty => simp [weight,collect]
  | @insert i J hi ih =>
    rw [sum_insert hi]
    refine le_trans ?_ ((weight_or L (P i) (collect J P)).trans (add_le_add le_rfl ih))
    exact weight_mono L fun l m h => by simpa [collect,either] using h

def cross (A B : ℝ → Prop) := either (rect A B) (rect B A)

lemma weight_cross (L : Finset ℝ) (A B : ℝ → Prop) :
    weight L (cross A B) ≤ 2 * mass L A * mass L B := by
  refine (weight_or L _ _).trans ?_
  rw [weight_rect,weight_rect]
  exact le_of_eq (by ring)

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V) (x : ℝ → V → ℝ)

def localPairs (i : V) := either (cross (active x i) (fresh G p x i))
  (collect (children G p i) fun j =>
    either (cross (inherited G p x i j) (born G p x i j))
      (rect (born G p x i j) (born G p x i j)))

lemma local_weight (L : Finset ℝ) (i : V) :
    weight L (localPairs G p x i) ≤ 2 * mass L (active x i) * mass L (fresh G p x i) +
      ∑ j ∈ children G p i, (2 * mass L (inherited G p x i j) * mass L (born G p x i j) +
        mass L (born G p x i j) ^ 2) := by
  unfold localPairs
  refine (weight_or L _ _).trans (add_le_add (weight_cross _ _ _) ?_)
  refine (weight_collect _ _ _).trans (sum_le_sum fun j _ => ?_)
  refine (weight_or L _ _).trans (add_le_add (weight_cross _ _ _) ?_)
  rw [weight_rect, sq]

def listed (i : V) (l : ℝ) := active x i l ∨ parentOn G p x i l
def overlap : Rel := fun l m => ∃ i, active x i l ∧ active x i m

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma expand_list {i j : V} (a : G.Adj i j) (e : p j = i) (l : ℝ)
    (h : listed G p x j l) :
    active x i l ∨ inherited G p x i j l ∨ born G p x i j l := by
  by_cases b : active x i l
  · exact .inl b
  have c := h.resolve_right (fun h' => b (e ▸ h'.2))
  have z : x l i = 0 := not_not.mp b
  by_cases d : parentOn G p x i l
  · exact .inr (.inl ⟨⟨z,d⟩,c⟩)
  exact .inr (.inr ⟨⟨⟨z,j,a,c⟩,d⟩,c⟩)

variable {G p x} {r : V}
lemma Rooted.cover (h : Rooted G r p) (x : ℝ → V → ℝ) (l m : ℝ)
    (o : overlap x l m) :
    either (rect (active x r) (active x r)) (collect univ (localPairs G p x)) l m := by
  obtain ⟨v,a,b⟩ := o
  let J := univ.filter fun j => listed G p x j l ∧ listed G p x j m
  have mem (j : V) : j ∈ J ↔ listed G p x j l ∧ listed G p x j m := by simp [J]
  obtain ⟨j,hj,hmin⟩ := exists_min_image J (fun j => G.dist j r)
    ⟨v,(mem v).mpr ⟨.inl a,.inl b⟩⟩
  obtain ⟨u,w⟩ := (mem j).mp hj
  by_cases e : j = r
  · subst j
    left
    simpa [rect,listed,parentOn,h.fixed] using And.intro u w
  obtain ⟨adj,d⟩ := h.up j e
  let i := p j
  have ne : ¬ (listed G p x i l ∧ listed G p x i m) :=
    fun t => d.not_ge (hmin i ((mem i).mpr t))
  have ch : j ∈ children G p i := mem_filter.mpr ⟨mem_univ _,adj.symm,rfl⟩
  right
  refine ⟨i,mem_univ _,?_⟩
  have step (q : ℝ) (hq : listed G p x j q) := expand_list G p x adj.symm rfl q hq
  rcases step l u with al | il | bl <;> rcases step m w with am | im | bm
  · exact (ne ⟨.inl al,.inl am⟩).elim
  · exact (ne ⟨.inl al,.inr im.1.2⟩).elim
  · exact .inl (.inl ⟨al,bm.1⟩)
  · exact (ne ⟨.inr il.1.2,.inl am⟩).elim
  · exact (ne ⟨.inr il.1.2,.inr im.1.2⟩).elim
  · exact .inr ⟨j,ch,.inl (.inl ⟨il,bm⟩)⟩
  · exact .inl (.inr ⟨bl.1,am⟩)
  · exact .inr ⟨j,ch,.inl (.inr ⟨bl,im⟩)⟩
  exact .inr ⟨j,ch,.inr ⟨bl,bm⟩⟩

/-- All ordered pairs of distinct labels or equal labels sharing a nonzero
coordinate. Each label contributes the square of its signed value. -/
theorem ordered_pairs (ht : G.IsTree) (L : Finset ℝ) (x : ℝ → V → ℝ)
    (hx : ∀ l ∈ L, G.adjMatrix ℝ *ᵥ x l = l • x l) :
    weight L (overlap x) ≤ 8 * ∑ l ∈ L, l^2 *
      ((univ.filter fun i => x l i ≠ 0).card : ℝ) := by
  obtain ⟨r⟩ := ht.connected.nonempty
  obtain ⟨p,h⟩ := root_tree G ht r
  refine (weight_mono L (h.cover x)).trans ((weight_or L _ _).trans ?_)
  rw [weight_rect, ← sq]
  refine le_trans (add_le_add le_rfl ((weight_collect L _ _).trans
    (sum_le_sum fun i _ => local_weight G p x L i))) ((h.charge L x hx).trans ?_)
  simp only [mul_assoc]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold mass active
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun l hl => ?_
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast slots G p h.orient (hx l hl)
end
end TreeSwitch.Cut
