module

public import Spanning.EulerTokens
public import Spanning.EulerBalance
public import Spanning.EulerTripleCode

@[expose] public section
namespace Spanning.Euler
open Classical

/-- A positive term may be extracted with no repeated endpoint. -/
theorem Triple.positive_nodup {α : Type} {G : List (α × α)} (nd : (ends G).Nodup)
    (f : List α → Nat) (pos : 0 < pairSum G f) :
    ∃ s, s.Nodup ∧ Triple.Selects G s ∧ 0 < f s := by
  induction G generalizing f with
  | nil => exact ⟨[],by simp,⟨fun _ h => h,by simp⟩,pos⟩
  | cons e G ih =>
    obtain ⟨x,y⟩ := e
    simp only [ends,List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨⟨ne,nx⟩,ny,tail⟩ := nd
    rw [pairSum] at pos
    obtain ⟨a,side,pa⟩ : ∃ a, (a = x ∨ a = y) ∧ 0 < pairSum G (fun s => f (a :: s)) := by
      by_cases left : 0 < pairSum G (fun s => f (x :: s))
      · exact ⟨x,.inl rfl,left⟩
      exact ⟨y,.inr rfl,by omega⟩
    obtain ⟨s,ns,p,fs⟩ := ih tail _ pa
    have xs : x ∉ s := fun h => nx (p.1 h)
    have ys : y ∉ s := fun h => ny (p.1 h)
    have fresh : a ∉ ends G := by rcases side with rfl|rfl <;> assumption
    refine ⟨a::s,List.nodup_cons.mpr ⟨fun h => fresh (p.1 h),ns⟩,⟨?_,?_⟩,fs⟩
    · intro j hj
      simp only [ends,List.mem_cons]
      rcases List.mem_cons.mp hj with rfl|h
      · rcases side with rfl|rfl <;> simp
      exact .inr (.inr (p.1 h))
    intro u v uv
    rcases List.mem_cons.mp uv with h|h
    · cases h
      rcases side with rfl|rfl <;> simp [ne,Ne.symm ne,xs,ys]
    obtain ⟨ue,ve⟩ := Triple.mem_ends u v h
    have ua : u ≠ a := fun e => fresh (e ▸ ue)
    have va : v ≠ a := fun e => fresh (e ▸ ve)
    simpa only [List.mem_cons,ua,va,false_or] using p.2 u v h

variable {n k : Nat} {E : Digraph n} {P : List (Fin n)} {s : List (Token n)}

def orient (E : Digraph n) (s : List (Token n)) : Digraph n :=
  fun i j => Forced E i j ∨ (some j,some i) ∈ s

noncomputable def tokenHalf (E : Digraph n) (P : List (Fin n)) (a : Option (Fin n)) :=
  countAt Prod.fst (ends (tokens E P)) a / 2

private theorem incidence {G : TokenEdges n} {a : Token n} (ha : a ∈ ends G) :
    ∃ b, (a,b) ∈ G ∨ (b,a) ∈ G := by
  induction G with
  | nil => contradiction
  | cons e G ih =>
    obtain ⟨x,y⟩ := e
    simp only [ends,List.mem_cons] at ha
    rcases ha with rfl|rfl|h
    · exact ⟨y,.inl (by simp)⟩
    · exact ⟨x,.inr (by simp)⟩
    obtain ⟨b,p⟩ := ih h
    exact ⟨b,p.imp (.tail _) (.tail _)⟩

variable (sc : Semicomplete E) (np : P.Nodup)
  (inside : ∀ i j, E i j → E j i → i ∈ P ∧ j ∈ P)
  (sel : Triple.Selects (tokens E P) s)

include sc np inside in
theorem tokens_evenAt (V : List (Option (Fin n))) :
    EvenAt Prod.fst (tokenHalf E P) V (tokens E P) := by
  intro a _
  have eq : atSite (Prod.fst : Token n → _) a =
      fun e => @decide (e.1 = a) (propDecidable _) := by
    funext e
    unfold atSite
    congr 1
  rw [eq]
  exact tokens_even sc np inside a

include sc np inside sel in
theorem orient_choice (i j) (ij : E i j) (ji : E j i) :
    (some i,some j) ∈ s ↔ (some j,some i) ∉ s := by
  obtain ⟨b,h|h⟩ := incidence ((tokens_link sc np inside (some i) (some j)).mpr ⟨ij,ji⟩)
  · rw [(tokens_pair h).1] at h
    exact sel.2 _ _ h
  have eq := congrArg Prod.swap (tokens_pair h).1
  simp only [Prod.swap_prod_mk,Prod.swap_swap] at eq
  subst b
  have := sel.2 _ _ h
  grind

include sc np sel in
theorem orient_subgraph : Subgraph (orient E s) E := by
  rintro i j (f|p)
  · exact f.1
  exact (((tokens_mem sc np _ _).mp (sel.1 p)).2.2).2

include sc np inside sel in
theorem orient_tournament : Tournament (orient E s) := by
  have sub := orient_subgraph sc np sel
  refine ⟨⟨fun i h => sc.1 i (sub i i h),?_⟩,?_⟩
  · intro i j ne
    by_cases ij : E i j
    · by_cases ji : E j i
      · by_cases c : (some j,some i) ∈ s
        · exact .inl (.inr c)
        exact .inr (.inr ((orient_choice sc np inside sel i j ij ji).mpr c))
      exact .inl (.inl ⟨ij,ji⟩)
    exact .inr (.inl ⟨(sc.2 i j ne).resolve_left ij,ij⟩)
  intro i j a b
  have ij := sub i j a
  have ji := sub j i b
  exact (orient_choice sc np inside sel i j ij ji).mp
    (b.resolve_left fun f => f.2 ij) (a.resolve_left fun f => f.2 ji)

/- Each forced predecessor and each selected endpoint at i contributes
a distinct predecessor, except possibly the auxiliary endpoint. -/
include sc np inside sel in
theorem orient_count (ns : s.Nodup) (i : Fin n) :
    indeg (Forced E) i + (s.filter (atSite Prod.fst (some i))).length ≤
      indeg (orient E s) i + indeg (digons E) i % 2 := by
  let enc := fun j : Fin n => (some i,some j)
  let row (T : Digraph n) := ((List.finRange n).filter fun j => decide (T j i)).map enc
  have length (T) : (row T).length = indeg T i := by rw [indeg_eq_filter]; simp [row]
  have mem (T) (j) : (some i,some j) ∈ row T ↔ T j i := by simp [row,enc]
  let F := row (Forced E)
  let S := s.filter (atSite Prod.fst (some i))
  let U := row (orient E s)
  let Z : List (Token n) := if indeg (digons E) i % 2 = 1 then [(some i,none)] else []
  have nf : F.Nodup := by
    apply List.Pairwise.map _ _ ((List.nodup_finRange n).filter _)
    exact fun _ _ ne eq => ne (Option.some.inj (congrArg Prod.snd eq))
  have nd : (F ++ S).Nodup := by
    refine List.nodup_append.mpr ⟨nf,ns.filter _,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have f : Forced E j i := of_decide_eq_true (List.mem_filter.mp hj).2
    have e := ((tokens_link sc np inside (some i) (some j)).mp
      (sel.1 (List.mem_filter.mp hb).1))
    exact f.2 e.1
  have sub : F ++ S ⊆ U ++ Z := by
    intro e he
    apply List.mem_append.mpr
    rcases List.mem_append.mp he with h|h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact .inl ((mem _ _).mpr (.inl (of_decide_eq_true (List.mem_filter.mp hj).2)))
    obtain ⟨a,b⟩ := e
    obtain ⟨h,eq⟩ := List.mem_filter.mp h
    simp [atSite] at eq
    subst a
    cases b with
    | some j => exact .inl ((mem _ j).mpr (.inr h))
    | none =>
      have odd : indeg (digons E) i % 2 = 1 :=
        (tokens_link sc np inside _ _).mp (sel.1 h)
      exact .inr (by simp [Z,odd])
  have lz : Z.length = indeg (digons E) i % 2 := by
    unfold Z
    split <;> simp <;> omega
  have le := nd.length_le_of_subset sub
  simpa only [List.length_append,F,U,S,length,lz] using le

include sc np inside sel in
theorem orient_degree {V : List (Option (Fin n))} (ns : s.Nodup)
    (bal : Balanced Prod.fst (tokenHalf E P) V s)
    (i : Fin n) (hi : some i ∈ V) (w : 2*k ≤ weight E i) :
    k ≤ indeg (orient E s) i ∧ tokenHalf E P (some i) - 1 ≤ indeg (orient E s) i := by
  have le := orient_count sc np inside sel ns i
  rw [bal _ hi] at le
  unfold tokenHalf at le ⊢
  rw [tokens_count sc np inside i] at le ⊢
  unfold weight at w
  rw [indeg_split] at w
  omega

end Spanning.Euler
