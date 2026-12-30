module

public import Spanning.EulerPair
public import Spanning.EulerForest
public import Spanning.EulerCorrectionCut

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n : Nat} {E : Digraph n} {P : List (Fin n)}

abbrev Token (n : Nat) := Option (Fin n) × Option (Fin n)
abbrev TokenEdges (n : Nat) := List (Token n × Token n)

/-- The simple graph of pairs still free to be oriented. -/
def digons (E : Digraph n) : Digraph n := fun i j => E i j ∧ E j i

/-- Adjoin one auxiliary vertex, labelled none, to correct odd degrees. -/
def Link (E : Digraph n) : Option (Fin n) → Option (Fin n) → Prop
  | some i, some j => digons E i j
  | some i, none => indeg (digons E) i % 2 = 1
  | none, some i => indeg (digons E) i % 2 = 1
  | none, none => False

theorem link_symm (E : Digraph n) (a b) : Link E a b → Link E b a := by
  cases a <;> cases b <;> simp [Link,digons] <;> grind

theorem link_irrefl (sc : Semicomplete E) (a) : ¬ Link E a a := by
  cases a <;> simp [Link,digons,sc.1]

/-- Enumerate the free edges once. Each endpoint label records the
vertex at which it is located and the vertex at the opposite end. -/
noncomputable def build (E : Digraph n) : List (Option (Fin n)) → TokenEdges n
  | [] => []
  | x :: xs =>
    ((xs.filter fun y => decide (Link E x y)).map fun y => ((x,y),(y,x))) ++ build E xs

noncomputable def tokens (E : Digraph n) (P : List (Fin n)) : TokenEdges n :=
  build E (none :: P.map some)

theorem tokens_pair {a b : Token n} (mem : (a,b) ∈ tokens E P) :
    b = a.swap ∧ Link E a.1 a.2 := by
  unfold tokens at mem
  generalize none :: P.map some = L at mem
  induction L with
  | nil => simp [build] at mem
  | cons x xs ih =>
    rw [build] at mem
    rcases List.mem_append.mp mem with first|tail
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp first
      cases eq
      exact ⟨rfl,of_decide_eq_true (List.mem_filter.mp hy).2⟩
    exact ih tail

private theorem row_mem (x : Option (Fin n)) (xs : List (Option (Fin n))) (a b) :
    (a,b) ∈ ends (xs.map fun y => ((x,y),(y,x))) ↔
      (a = x ∧ b ∈ xs) ∨ (b = x ∧ a ∈ xs) := by
  induction xs with
  | nil => simp [ends]
  | cons y ys ih =>
    simp only [List.map_cons,ends,List.mem_cons,Prod.mk.injEq,ih]
    grind

private theorem row_nd (x : Option (Fin n)) (xs : List (Option (Fin n)))
    (fresh : x ∉ xs) (nd : xs.Nodup) :
    (ends (xs.map fun y => ((x,y),(y,x)))).Nodup := by
  induction xs with
  | nil => simp [ends]
  | cons y ys ih =>
    obtain ⟨ne,rest⟩ := not_or.mp (fun h => fresh (List.mem_cons.mpr h))
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,ends,List.nodup_cons,List.mem_cons,Prod.mk.injEq,row_mem]
    have := ih rest tail
    grind

private theorem build_spec (sc : Semicomplete E) (L : List (Option (Fin n))) (nd : L.Nodup) :
    (ends (build E L)).Nodup ∧
    ∀ a b, (a,b) ∈ ends (build E L) ↔ a ∈ L ∧ b ∈ L ∧ Link E a b := by
  induction L with
  | nil => simp [build,ends]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨dist,mem⟩ := ih tail
    rw [build,ends_append]
    constructor
    · refine List.nodup_append.mpr ⟨row_nd x _ (fun h => fresh (List.mem_filter.mp h).1)
        (tail.filter _),dist,?_⟩
      rintro ⟨a,b⟩ ab p hp eq
      subst p
      rcases (row_mem _ _ _ _).mp ab with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact fresh ((mem _ _).mp hp).1
      exact fresh ((mem _ _).mp hp).2.1
    intro a b
    simp only [List.mem_append,row_mem,List.mem_filter,decide_eq_true_eq,mem,List.mem_cons]
    have := link_irrefl sc x
    have := link_symm E a b
    have := link_symm E b a
    grind

theorem tokens_nodup (sc : Semicomplete E) (np : P.Nodup) :
    (ends (tokens E P)).Nodup := by
  have nd : (P.map some).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Option.some.inj eq)) np
  exact (build_spec sc (none :: P.map some) (List.nodup_cons.mpr ⟨by simp,nd⟩)).1

theorem tokens_mem (sc : Semicomplete E) (np : P.Nodup) (a b) :
    (a,b) ∈ ends (tokens E P) ↔
      a ∈ none :: P.map some ∧ b ∈ none :: P.map some ∧ Link E a b := by
  have nd : (P.map some).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Option.some.inj eq)) np
  exact (build_spec sc (none :: P.map some) (List.nodup_cons.mpr ⟨by simp,nd⟩)).2 a b

variable (sc : Semicomplete E) (np : P.Nodup)
  (inside : ∀ i j, E i j → E j i → i ∈ P ∧ j ∈ P)

include inside in
theorem digons_outside (i) (hi : i ∉ P) : indeg (digons E) i = 0 := by
  rw [indeg_eq_filter,List.filter_eq_nil_iff.mpr]
  · rfl
  intro j _
  simp only [decide_eq_true_eq]
  exact fun h => hi (inside i j h.2 h.1).1

include sc np inside in
theorem tokens_link (a b) : (a,b) ∈ ends (tokens E P) ↔ Link E a b := by
  rw [tokens_mem sc np]
  refine ⟨fun h => h.2.2,fun h => ?_⟩
  have aux (u v) (e : Link E u v) : u ∈ none :: P.map some := by
    cases u with
    | none => simp
    | some i =>
      suffices i ∈ P by simp [this]
      cases v with
      | none =>
        by_cases hi : i ∈ P
        · exact hi
        simp [Link,digons_outside inside i hi] at e
      | some j => exact (inside i j e.1 e.2).1
  exact ⟨aux _ _ h,aux _ _ (link_symm E a b h),h⟩

include sc np in
theorem tokens_bound (a) :
    countAt Prod.fst (ends (tokens E P)) a / 2 ≤ (P.length+1)/2 := by
  let L := (none :: P.map some).map fun b => (a,b)
  have le : countAt Prod.fst (ends (tokens E P)) a ≤ L.length := by
    apply List.Nodup.length_le_of_subset ((tokens_nodup sc np).filter _)
    rintro ⟨u,v⟩ h
    obtain ⟨mem,eq⟩ := List.mem_filter.mp h
    exact List.mem_map.mpr ⟨v,((tokens_mem sc np u v).mp mem).2.1,
      Prod.ext (@of_decide_eq_true _ (propDecidable _) eq).symm rfl⟩
  simp [L] at le
  omega

include sc np inside in
theorem tokens_count (i) :
    countAt Prod.fst (ends (tokens E P)) (some i) =
      indeg (digons E) i + indeg (digons E) i % 2 := by
  let D := (List.finRange n).filter fun j => decide (digons E j i)
  have len : indeg (digons E) i = D.length := indeg_eq_filter _ _
  let N := if D.length%2 = 1 then none :: D.map some else D.map some
  have nd : (D.map some).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Option.some.inj eq))
      ((List.nodup_finRange n).filter _)
  have nn : N.Nodup := by unfold N; split <;> simp [nd]
  have spec (b) : b ∈ N ↔ Link E (some i) b := by
    cases b with
    | none => unfold N; split <;> simp [Link,len] <;> omega
    | some j =>
      unfold N
      split <;> simp [D,Link,digons,and_comm]
  let W := N.map fun b => (some i,b)
  have nw : W.Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (congrArg Prod.snd eq)) nn
  unfold countAt
  have eq : ((ends (tokens E P)).filter fun e => @decide (e.1 = some i) (propDecidable _)).Perm W := by
    apply (List.perm_ext_iff_of_nodup ((tokens_nodup sc np).filter _) nw).mpr
    rintro ⟨a,b⟩
    simp only [W,List.mem_filter,tokens_link sc np inside,List.mem_map,spec,Prod.mk.injEq,
      decide_eq_true_eq]
    grind
  have eq' := eq.length_eq
  simp only [W,List.length_map] at eq'
  rw [len]
  change _ = D.length + D.length % 2
  rw [eq']
  unfold N
  split <;> simp <;> omega

/-- In an even list, if all ordinary locations have even multiplicity,
so does the auxiliary location. Remove one location at a time. -/
private theorem aux_even (Q : List (Fin n)) (W : List (Token n))
    (loc : ∀ e ∈ W, e.1 ∈ none :: Q.map some)
    (ev : ∀ i ∈ Q, countAt Prod.fst W (some i) % 2 = 0) (len : W.length % 2 = 0) :
    countAt Prod.fst W none % 2 = 0 := by
  induction Q generalizing W with
  | nil =>
    have eq : (W.filter fun e => @decide (e.1 = none) (propDecidable _)) = W := by
      apply List.filter_eq_self.mpr
      intro e h
      simpa using loc e h
    unfold countAt
    rw [eq,len]
  | cons i Q ih =>
    let p := fun e : Token n => @decide (e.1 = some i) (propDecidable _)
    let V := W.filter fun e => !p e
    have same (a) (ne : a ≠ some i) : countAt Prod.fst V a = countAt Prod.fst W a := by
      unfold countAt V
      rw [List.filter_filter]
      congr 2
      funext e
      by_cases h : e.1 = a
      · simp [p,h,ne]
      simp [p,h]
    rw [← same none (by simp)]
    apply ih V
    · intro e h
      obtain ⟨hw,hn⟩ := List.mem_filter.mp h
      have := loc e hw
      simp only [List.map_cons,List.mem_cons] at this
      simp [p] at hn
      exact List.mem_cons.mpr (this.imp_right fun h => h.resolve_left hn)
    · intro j hj
      by_cases e : j = i
      · subst j
        change (V.filter p).length % 2 = 0
        unfold V
        rw [List.filter_filter]
        simp
        rw [List.filter_eq_nil_iff.mpr (by simp)]
        rfl
      rw [same _ (by simp [e])]
      exact ev j (by simp [hj])
    · have part := (List.filter_append_perm p W).length_eq
      rw [List.length_append] at part
      have even : (W.filter p).length % 2 = 0 := ev i (by simp)
      unfold V
      omega

include sc np inside in
theorem tokens_even (a) :
    countAt Prod.fst (ends (tokens E P)) a =
      2 * (countAt Prod.fst (ends (tokens E P)) a / 2) := by
  have ordinary (i) : countAt Prod.fst (ends (tokens E P)) (some i) % 2 = 0 := by
    rw [tokens_count sc np inside i]
    omega
  cases a with
  | some i => have := ordinary i; omega
  | none =>
    have := aux_even P (ends (tokens E P))
      (fun e mem => ((tokens_mem sc np e.1 e.2).mp mem).1)
      (fun i _ => ordinary i) (by rw [ends_length]; omega)
    omega

theorem indeg_split (E : Digraph n) (i) :
    indeg E i = indeg (Forced E) i + indeg (digons E) i := by
  unfold indeg
  rw [← sum_add]
  congr 2
  funext j
  by_cases h : E i j <;> simp [Forced,digons,h]

end Spanning.Euler
