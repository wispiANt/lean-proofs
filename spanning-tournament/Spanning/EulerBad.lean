module

public import Spanning.EulerEvent

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {D T : Digraph n} {P X Y S : List (Fin n)} {s : List (Token n)}

theorem fails_perm (p : X.Perm Y) : Fails D X k s ↔ Fails D Y k s := by
  have pe : PermEntry D X = PermEntry D Y := by
    funext j
    simp only [PermEntry,p.mem_iff]
  have bl : belongs X = belongs Y := by
    funext j x
    simp only [belongs,(p.map some).mem_iff]
  unfold Fails groups locked
  simp only [p.mem_iff,p.length_eq,pe,bl]

private theorem scores (t : Tournament T) (nx : X.Nodup) (lx : 0 < X.length)
    (low : ∀ i ∈ X, 1 ≤ entries T X i) :
    3 ≤ X.length ∧ (X.length = 3 → ∀ i ∈ X, entries T X i = 1) := by
  have count (L : List (Fin n)) (sub : L ⊆ X) :
      L.length ≤ (L.map (entries T X)).sum ∧
      (L.length = (L.map (entries T X)).sum → ∀ i ∈ L, entries T X i = 1) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨le,eq⟩ := ih fun _ h => sub (.tail _ h)
      have := low i (sub (by simp))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      refine ⟨by omega,?_⟩
      intro sat j hj
      rcases List.mem_cons.mp hj with rfl|h
      · omega
      exact eq (by omega) j h
  obtain ⟨le,eq⟩ := count X fun _ h => h
  have c := internal_count t nx
  constructor
  · apply Nat.le_of_mul_le_mul_right _ lx
    omega
  intro l
  apply eq
  rw [l] at c ⊢
  omega

private theorem row (t : Tournament T) (nx : X.Nodup) (small : S.length < k)
    (pred : ∀ i ∈ X, ∀ j, T j i → j ∈ X ∨ j ∈ S)
    (i) (hi : i ∈ X) (deg : k ≤ indeg T i) :
    1 ≤ entries T X i ∧ indeg T i + 2 ≤ k + X.length ∧
    (entries T X i = 1 → ∀ j ∈ S, T j i) := by
  let A := X.filter fun j => decide (T j i)
  let B := (List.finRange n).filter fun j => decide (T j i)
  have nd : B.Nodup := (List.nodup_finRange n).filter _
  have sub : B ⊆ A ++ S := by
    intro j hj
    have ji := (List.mem_filter.mp hj).2
    apply List.mem_append.mpr
    exact (pred i hi j (of_decide_eq_true ji)).imp_left fun h => List.mem_filter.mpr ⟨h,ji⟩
  have le := nd.length_le_of_subset sub
  rw [List.length_append] at le
  have l : indeg T i = B.length := indeg_eq_filter T i
  have lt : A.length < X.length := by
    have fresh : i ∉ A := fun h => t.1.1 i (of_decide_eq_true (List.mem_filter.mp h).2)
    have inc : i :: A ⊆ X := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact hi
      exact (List.mem_filter.mp h).1
    exact (List.nodup_cons.mpr ⟨fresh,nx.filter _⟩).length_le_of_subset inc
  change 1 ≤ A.length ∧ _ ∧ (A.length = 1 → _)
  refine ⟨by omega,by omega,?_⟩
  intro eq j hj
  apply Classical.byContradiction
  intro bad
  have fresh : j ∉ B := fun h => bad (of_decide_eq_true (List.mem_filter.mp h).2)
  have sub' : j :: B ⊆ A ++ S := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact List.mem_append.mpr (.inr hj)
    exact sub h
  have := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset sub'
  rw [List.length_cons,List.length_append] at this
  omega

theorem euler_bad (sc : Semicomplete D) (np : P.Nodup)
    (inside : ∀ i j, D i j → D j i → i ∈ P ∧ j ∈ P)
    (degree : ∀ i ∈ P, 2*k-2 ≤ indeg D i ∧ 2*k ≤ weight D i)
    (sel : Triple.Selects (tokens D P) s) (ns : s.Nodup)
    (bal : Balanced Prod.fst (tokenHalf D P) (none :: (List.finRange n).map some) s)
    (b : Bad k (orient D s) X Y) (xp : X ⊆ P) :
    3 ≤ X.length ∧ (∀ i ∈ X, tokenHalf D P (some i) ≤ k + X.length - 1) ∧ Fails D X k s := by
  let H := (groups D X).filter fun j => s.any (belongs X j)
  let S := locked D X ++ H
  have t := orient_tournament sc np inside sel
  have hit (j) : s.any (belongs X j) = true ↔ ∃ i ∈ X, (some i,some j) ∈ s := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨a,b⟩,h,yes⟩
      simp only [belongs,decide_eq_true_eq,List.mem_map] at yes
      obtain ⟨⟨i,hi,rfl⟩,rfl⟩ := yes
      exact ⟨i,hi,h⟩
    rintro ⟨i,hi,h⟩
    exact ⟨_,h,by simp [belongs,hi]⟩
  have spec (j) : j ∈ S ↔ j ∉ X ∧ ∃ i ∈ X, orient D s j i := by
    simp only [S,H,locked,groups,List.mem_append,List.mem_filter,List.mem_finRange,
      true_and,hit,PermEntry,orient]
    grind
  have nd : S.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _,
      ((List.nodup_finRange _).filter _).filter _,?_⟩
    intro i hi j hj eq
    subst j
    simp only [H,groups,locked,List.mem_filter,decide_eq_true_eq] at hi hj
    exact hj.1.2.2 hi.2.2
  have allnd : ((X ++ Y) ++ S).Nodup := by
    refine List.nodup_append.mpr ⟨b.nd t,nd,?_⟩
    intro i hi j hj eq
    subst j
    obtain ⟨out,x,hx,e⟩ := (spec i).mp hj
    exact t.2 x i (b.cross x hx i ((List.mem_append.mp hi).resolve_left out)) e
  have small : S.length < k := by
    have le := allnd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    simp only [List.length_append,List.length_finRange] at le
    have := b.size
    omega
  have pred (i) (hi : i ∈ X) (j) (e : orient D s j i) : j ∈ X ∨ j ∈ S :=
    or_iff_not_imp_left.mpr fun h => (spec j).mpr ⟨h,i,hi,e⟩
  have deg (i) (hi : i ∈ X) := orient_degree sc np inside sel ns bal i (by simp)
    (degree i (xp hi)).2
  have bound (i) (hi : i ∈ X) := row t b.nx small pred i hi (deg i hi).1
  obtain ⟨lx,tight⟩ := scores t b.nx b.lx (fun i hi => (bound i hi).1)
  refine ⟨lx,?_,?_,?_⟩
  · intro i hi
    have := (bound i hi).2.1
    have := (deg i hi).2
    omega
  · unfold S at small
    rw [List.length_append] at small
    exact Nat.le_sub_one_of_lt small
  intro three j hj any i hi
  have js : j ∈ S := List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hj,any⟩))
  have ji := (bound i hi).2.2 (tight three i hi) j js
  have free : ¬ PermEntry D X j := by
    simp only [groups,List.mem_filter,decide_eq_true_eq] at hj
    exact hj.2.2
  have token := ji.resolve_left fun f => free ⟨i,hi,f⟩
  have link := (tokens_link sc np inside (some i) (some j)).mp (sel.1 token)
  exact ⟨⟨link.2,link.1⟩,token⟩

end Spanning.Euler
