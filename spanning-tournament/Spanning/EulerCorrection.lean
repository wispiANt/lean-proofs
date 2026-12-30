module

public import Spanning.EulerCorrectionCut
public import Spanning.EulerRestore
public import Spanning.EulerMenger

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {T D E A : Digraph n} {P : List (Fin n)}

/-- Make the chosen arcs permanent by removing their reverse directions. -/
def fixArcs (E A : Digraph n) : Digraph n := fun i j => E i j ∧ ¬ A j i

private theorem add_degree {E F G : Digraph n}
    (union : ∀ i j, E i j ↔ F i j ∨ G i j)
    (dis : ∀ i j, F i j → ¬ G i j) (i) : indeg E i = indeg F i + indeg G i := by
  unfold indeg
  rw [← sum_add]
  have eq : (fun j => if E j i then 1 else 0) =
      (fun j => (if F j i then 1 else 0) + (if G j i then 1 else 0)) := by
    funext j
    by_cases f : F j i
    · simp [union,f,dis j i f]
    simp [union,f]
  rw [eq]

/-- We lose one available entry per chosen exit and gain one permanent
entry per chosen incoming edge. The two changes cancel at internal vertices. -/
theorem fix_degrees (arcs : ∀ i j, A i j → (E i j ∧ E j i) ∧ ¬ A j i) (i) :
    indeg (fixArcs E A) i + indeg (rev A) i = indeg E i ∧
    indeg (Forced (fixArcs E A)) i = indeg (Forced E) i + indeg A i := by
  constructor
  · symm
    apply add_degree
    · intro j l
      constructor
      · intro e
        by_cases a : A l j
        · exact .inr a
        exact .inl ⟨e,a⟩
      · exact fun h => h.elim (fun e => e.1) (fun a => (arcs l j a).1.2)
    exact fun _ _ e => e.2
  apply add_degree
  · intro j l
    constructor
    · intro e
      by_cases a : A j l
      · exact .inr a
      exact .inl ⟨e.1.1,fun r => e.2 ⟨r,a⟩⟩
    rintro (e|a)
    · exact ⟨⟨e.1,fun back => e.2 (arcs l j back).1.1⟩,fun back => e.2 back.1⟩
    exact ⟨⟨(arcs j l a).1.1,(arcs j l a).2⟩,fun back => back.2 a⟩
  exact fun j l e a => e.2 (arcs j l a).1.2

private theorem fix_semicomplete (sc : Semicomplete E)
    (arcs : ∀ i j, A i j → (E i j ∧ E j i) ∧ ¬ A j i) : Semicomplete (fixArcs E A) := by
  refine ⟨fun i e => sc.1 i e.1,?_⟩
  intro i j ne
  by_cases a : A i j
  · exact .inl ⟨(arcs i j a).1.1,(arcs i j a).2⟩
  by_cases b : A j i
  · exact .inr ⟨(arcs j i b).1.1,(arcs j i b).2⟩
  exact (sc.2 i j ne).imp (fun e => ⟨e,b⟩) (fun e => ⟨e,a⟩)

/-- Restrict all exterior pairs to T, then fix disjoint paths of digons
from surplus vertices to those of weight below 2k. -/
theorem degree_correction (hk : 18 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (t : Tournament T)
    (sub : Subgraph T D) (np : P.Nodup) (size : P.length ≤ 3*k)
    (keep : ∀ i j, i ∉ P → j ∈ P → D i j → T i j) :
    ∃ U : Digraph n, Semicomplete U ∧ Subgraph U D ∧ Local T U P ∧
      ∀ i ∈ P, 2*k-2 ≤ indeg U i ∧ 2*k ≤ indeg U i + indeg (Forced U) i := by
  let E : Digraph n := fun i j => T i j ∨ (i ∈ P ∧ j ∈ P ∧ D i j)
  have sc : Semicomplete E := ⟨fun i e => e.elim (t.1.1 i) (fun q => d.1 i q.2.2),
    fun i j ne => (t.1.2 i j ne).imp Or.inl Or.inl⟩
  have ed : Subgraph E D := fun i j e => e.elim (sub i j) (fun q => q.2.2)
  have retained (i) (ip : i ∈ P) (j) (ji : D j i) : E j i := by
    by_cases jp : j ∈ P
    · exact .inr ⟨jp,ip,ji⟩
    exact .inl (keep j i jp ip ji)
  have internal (i) (_ip : i ∈ P) (j) (ji : E j i) (ij : E i j) : j ∈ P := by
    rcases ji with a|q
    · exact (ij.resolve_left (t.2 j i a)).2.1
    exact q.1
  let B := P.filter fun i => decide (weight E i < 2*k)
  let R := P.filter fun i => decide (2*k < weight E i)
  let G : Digraph n := fun i j => E i j ∧ E j i
  have mb (i) : i ∈ B ↔ i ∈ P ∧ weight E i < 2*k := by simp [B]
  have mr (i) : i ∈ R ↔ i ∈ P ∧ 2*k < weight E i := by simp [R]
  have nb : B.Nodup := np.filter _
  have rp : R ⊆ P := fun i ir => ((mr i).mp ir).1
  have bp : B ⊆ P := fun i ib => ((mb i).mp ib).1
  have low (i) (ib : i ∈ B) := ((mb i).mp ib).2
  have br (i) (ib : i ∈ B) (ir : i ∈ R) : False :=
    Nat.lt_asymm (low i ib) ((mr i).mp ir).2
  have out : ∃ i, i ∉ P := by
    apply Classical.byContradiction
    intro no
    have all : List.finRange n ⊆ P :=
      fun i _ => Classical.byContradiction fun ip => no ⟨i,ip⟩
    have := (List.nodup_finRange n).length_le_of_subset all
    rw [List.length_finRange] at this
    omega
  obtain ⟨A,arc,lim,first,rest⟩ := euler_menger (G := G) np nb bp rp br (by
    intro W U nw nu wp up bu outside cut
    exact correction_cut (by omega) sc d h out nb low retained internal nw nu wp up bu
      (fun i iu => Nat.le_of_not_lt fun ge => outside i iu ((mr i).mpr ⟨up iu,ge⟩)) cut)
  have arcs (i j) (e : A i j) : (E i j ∧ E j i) ∧ ¬ A j i := (arc i j e).2.2
  refine ⟨fixArcs E A,fix_semicomplete sc arcs,fun i j e => ed i j e.1,?_,?_⟩
  · exact fun i j e => e.1.imp_right (fun q => ⟨q.1,q.2.1⟩)
  intro i ip
  have same : indeg E i = indeg D i := by
    have eq (j) : E j i ↔ D j i := ⟨ed j i,retained i ip j⟩
    simp only [indeg,eq]
  have deg := strong_indeg h d.1 i
  obtain ⟨_,one⟩ := lim i
  obtain ⟨loss,gain⟩ := fix_degrees arcs i
  refine ⟨by omega,?_⟩
  by_cases ir : i ∈ R
  · have := ((mr i).mp ir).2
    unfold weight at this
    omega
  by_cases ib : i ∈ B
  · have := first i ib
    omega
  have ge : 2*k ≤ weight E i := Nat.le_of_not_lt fun l => ib ((mb i).mpr ⟨ip,l⟩)
  unfold weight at ge
  have := rest i ip ir
  omega

end Spanning.Euler
