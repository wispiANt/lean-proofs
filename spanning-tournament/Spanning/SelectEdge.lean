module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical
variable {n k g : Nat} {T D : Digraph n} {X Y L A B : List (Fin n)}

/-- Split a vertex list and retain the exact sizes of both parts. -/
theorem split_vertices (X : List (Fin n)) (P : Fin n → Prop) (nd : X.Nodup) :
    ∃ A B : List (Fin n), A.Nodup ∧ B.Nodup ∧ A.length + B.length = X.length ∧
      (∀ x, x ∈ A ↔ x ∈ X ∧ P x) ∧ (∀ x, x ∈ B ↔ x ∈ X ∧ ¬ P x) := by
  let p (x) := decide (P x)
  refine ⟨X.filter p,X.filter (fun x => !p x),nd.filter _,nd.filter _,?_,?_,?_⟩
  · simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  · simp [p]
  · simp [p]

theorem entries_le (T : Digraph n) (nd : A.Nodup) (sub : A ⊆ X) (x : Fin n) :
    entries T A x ≤ entries T X x := by
  unfold entries
  apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
  intro u hu
  obtain ⟨ha,e⟩ := List.mem_filter.mp hu
  exact List.mem_filter.mpr ⟨sub ha,e⟩

/-- A group with bounded scores has size at most twice the bound plus one.
At equality each vertex has already used its entire allowance internally. -/
theorem score_limit (t : Tournament T) (nd : A.Nodup)
    (bound : ∀ v ∈ A, entries T A v ≤ g) :
    A.length ≤ 2*g+1 ∧ (A.length = 2*g+1 → ∀ v ∈ A, entries T A v = g) := by
  have sum (L : List (Fin n)) (sub : L ⊆ A) :
      (L.map (entries T A)).sum ≤ g * L.length ∧
      ((L.map (entries T A)).sum = g * L.length → ∀ v ∈ L, entries T A v = g) := by
    induction L with
    | nil => simp
    | cons a l ih =>
      have head := bound a (sub (by simp))
      obtain ⟨le,sat⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      refine ⟨by omega,?_⟩
      intro eq v hv
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      · exact sat (by omega) v h
  obtain ⟨le,sat⟩ := sum A (fun _ h => h)
  have total := internal_count t nd
  have prod : A.length * A.length ≤ (2*g+1) * A.length := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  constructor
  · by_cases pos : 0 < A.length
    · exact Nat.le_of_mul_le_mul_right prod pos
    · omega
  · intro eq
    apply sat
    have e : A.length * A.length = (2*g+1) * A.length := congrArg (· * A.length) eq
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at e
    omega

/-- In a minimum source side, equality in the score limit is impossible
for a proper group of low scores. The other vertices would form a smaller source. -/
theorem good_tails_at {a : Nat} (t : Tournament T) (b : Bad k T X Y)
    (f : Floor k a T) (near : X.length ≤ a+2*g) (room : 2*g+1 < X.length) :
    ∃ L : List (Fin n), L.Nodup ∧ X.length ≤ L.length + 2*g ∧
      ∀ x ∈ L, x ∈ X ∧ g < entries (rev T) X x := by
  obtain ⟨A,L,na,nl,len,ma,ml⟩ := split_vertices X (fun v => entries (rev T) X v ≤ g) b.nx
  have sub : A ⊆ X := fun a ha => ((ma a).mp ha).1
  have cap (a) (ha : a ∈ A) : entries (rev T) A a ≤ g :=
    Nat.le_trans (entries_le _ na sub a) ((ma a).mp ha).2
  obtain ⟨le,sat⟩ := score_limit (rev_tournament t) na cap
  have small : A.length < 2*g+1 := by
    apply Nat.lt_of_le_of_ne le
    intro eq
    have beats (u) (hu : u ∈ L) (v) (hv : v ∈ A) : T u v := by
      obtain ⟨ux,high⟩ := (ml u).mp hu
      have fresh : u ∉ A := fun h => high ((ma u).mp h).2
      have ne : u ≠ v := fun e => fresh (e.symm ▸ hv)
      apply (t.1.2 u v ne).resolve_right
      intro vu
      have nd := List.nodup_cons.mpr ⟨fresh,na⟩
      have inc : u :: A ⊆ X := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|h
        · exact ux
        · exact sub h
      have extra := entries_le (rev T) nd inc v
      have full := sat eq v hv
      have old := ((ma v).mp hv).2
      have gain : entries (rev T) (u :: A) v = entries (rev T) A v + 1 := by
        simp [entries,rev,vu]
      omega
    have bad : Bad k T L (A ++ Y) := by
      have dis : (A ++ Y).Nodup := by
        refine List.nodup_append.mpr ⟨na,b.ny,?_⟩
        intro i hi j hj e
        exact b.disjoint t i (sub hi) (e.symm ▸ hj)
      refine ⟨nl,dis,by omega,by rw [List.length_append]; omega,?_,?_⟩
      · rw [List.length_append]
        have := b.size
        omega
      · intro u hu v hv
        rcases List.mem_append.mp hv with a|y
        · exact beats u hu v a
        · exact b.cross u ((ml u).mp hu).1 v y
    have := (f _ _ bad).1
    omega
  refine ⟨L,nl,by omega,?_⟩
  intro x hx
  obtain ⟨a,h⟩ := (ml x).mp hx
  exact ⟨a,Nat.lt_of_not_le h⟩

theorem good_tails (t : Tournament T) (b : Bad k T X Y)
    (f : Floor k X.length T) (room : 2*g+1 < X.length) :
    ∃ L : List (Fin n), L.Nodup ∧ X.length ≤ L.length + 2*g ∧
      ∀ x ∈ L, x ∈ X ∧ g < entries (rev T) X x :=
  good_tails_at t b f (by omega) room

/-- If no host arc enters L from B, deleting their complement costs at
least the host connectivity. -/
theorem separated (h : Strong D (2*k-1)) (nd : (L ++ B).Nodup)
    (ll : 0 < L.length) (lb : 0 < B.length)
    (dis : ∀ x ∈ L, x ∉ B) (none : ∀ y ∈ B, ∀ x ∈ L, ¬ D y x) :
    L.length + B.length + (2*k-1) ≤ n := by
  let s := (List.finRange n).filter fun u => decide (u ∉ L ++ B)
  have mem (u) : u ∈ s ↔ u ∉ L ++ B := by simp [s,List.mem_finRange]
  have ns : s.Nodup := (List.nodup_finRange n).filter _
  have all : ((L ++ B) ++ s).Nodup := by
    refine List.nodup_append.mpr ⟨nd,ns,?_⟩
    intro i hi j hj e
    exact (mem j).mp hj (e ▸ hi)
  have size := all.length_le_of_subset (l₂ := List.finRange n) (fun u _ => List.mem_finRange u)
  simp only [List.length_append,List.length_finRange] at size
  apply Nat.le_of_not_lt
  intro short
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos ll
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos lb
  have sx : x ∉ s := fun e => (mem x).mp e (List.mem_append.mpr (.inl hx))
  have sy : y ∉ s := fun e => (mem y).mp e (List.mem_append.mpr (.inr hy))
  obtain ⟨u,v,_,sv,ub,vb,e⟩ :=
    (strong_iff_cuts.mp h).2 s ns (by omega) (· ∈ B) y x sy sx hy (dis x hx)
  have live : v ∈ L ++ B := Classical.byContradiction fun r => sv ((mem v).mpr r)
  exact none u ub v ((List.mem_append.mp live).resolve_right vb) e

/-- The heads reached from L either exhaust Y or number at least
k minus the number of excluded source vertices. -/
theorem available (t : Tournament T) (h : Strong D (2*k-1)) (b : Bad k T X Y)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 0 < L.length) :
    ∃ H : List (Fin n), H.Nodup ∧ (Y.length ≤ H.length ∨ k + L.length ≤ H.length + X.length) ∧
      ∀ y ∈ H, y ∈ Y ∧ ∃ x ∈ L, D y x := by
  obtain ⟨H,B,nh,nb,len,mh,mb⟩ := split_vertices Y (fun y => ∃ x ∈ L, D y x) b.ny
  refine ⟨H,nh,?_,fun y hy => (mh y).mp hy⟩
  by_cases pos : 0 < B.length
  · have dis (x) (hx : x ∈ L) : x ∉ B :=
      fun bx => b.disjoint t x (sub hx) ((mb x).mp bx).1
    have nd : (L ++ B).Nodup := by
      refine List.nodup_append.mpr ⟨nl,nb,?_⟩
      intro x hx y hy e
      exact dis x hx (e.symm ▸ hy)
    have bound := separated h nd ll pos dis (fun y hy x hx e => ((mb y).mp hy).2 ⟨x,hx,e⟩)
    have := b.size
    exact .inr (by omega)
  · exact .inl (by omega)

private theorem high_head (t : Tournament T) (nd : B.Nodup) (sub : B ⊆ Y)
    (pos : 0 < B.length) :
    ∃ y ∈ B, B.length ≤ 2 * entries T Y y + 1 := by
  apply Classical.byContradiction
  intro no
  have cap (y) (hy : y ∈ B) : 2 * entries T B y + 1 < B.length := by
    have small : 2 * entries T Y y + 1 < B.length :=
      Nat.lt_of_not_le (fun e => no ⟨y,hy,e⟩)
    have := entries_le T nd sub y
    omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos pos
  have := cap y hy
  have bound (x) (hx : x ∈ B) : entries T B x ≤ (B.length-2)/2 := by
    have := cap x hx
    omega
  have := (score_limit t nd bound).1
  omega

/-- Select a flexible edge with sufficient internal scores for a flip
when the order is at least 5k/2 and the smallest side exceeds k/2. -/
theorem select_edge (t : Tournament T) (h : Strong D (2*k-1)) (b : Bad k T X Y)
    (f : Floor k X.length T) (big : k+2 ≤ 2*X.length) (order : 5*k ≤ 2*n) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ k < Y.length + entries (rev T) X x ∧
      k < X.length + entries T Y y ∧
      (k ≤ 2 * entries T Y y + 1 ∨ Y.length ≤ X.length + entries T Y y) := by
  have size := b.size
  have sides := (f _ _ b).2
  have total := (b.nd t).length_le_of_subset (l₂ := List.finRange n)
    (fun x _ => List.mem_finRange x)
  rw [List.length_append,List.length_finRange] at total
  let g := k - Y.length
  have room : 2*g+1 < X.length := by unfold g; omega
  obtain ⟨L,nl,ll,good⟩ := good_tails t b f room
  obtain ⟨H,nh,lh,hit⟩ := available t h b nl (fun x hx => (good x hx).1) (by omega)
  have pos : 0 < H.length := by unfold g at ll; omega
  obtain ⟨y,hy,score⟩ := high_head t nh (fun y hy => (hit y hy).1) pos
  obtain ⟨yy,x,hx,yx⟩ := hit y hy
  obtain ⟨xx,high⟩ := good x hx
  refine ⟨x,xx,y,yy,yx,?_⟩
  unfold g at ll high
  omega

end Spanning
