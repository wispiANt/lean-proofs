module

public import Spanning.Conflict

@[expose] public section
namespace Spanning
open Classical
variable {n j : Nat} {D : Digraph n} {x y : Fin n}

/-- The vertices that cannot be placed on u → z → v lie in the union
of the forced predecessors of u and the forced successors of v. -/
private theorem forbidden_cover (hj : 4 ≤ j) (hi : n ≤ 2*j+5) (d : Semicomplete D) (h : Strong D (2*j+1))
    (u v : Fin n) :
    ∃ bad : List (Fin n), bad.length ≤ n-(j+3) ∧
      ∀ z, z ≠ u → z ≠ v → ¬ (D u z ∧ D z v) → z ∈ bad := by
  have rd : Semicomplete (rev D) := ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩
  have inCap := forced_bound (r := j) d h u
  have outCap := forced_bound (r := j) rd (rev_strong h) v
  rw [indeg_eq_filter] at inCap outCap
  let L := (List.finRange n).filter fun z => decide (Forced D z u)
  let R := (List.finRange n).filter fun z => decide (Forced (rev D) z v)
  have l : L.length ≤ n-(2*j+2) := inCap
  have r : R.length ≤ n-(2*j+2) := outCap
  refine ⟨L ++ R,by rw [List.length_append]; omega,?_⟩
  intro z zu zv fail
  have := d.2 z u zu
  have := d.2 z v zv
  simp [L,R,List.mem_finRange,Forced,rev]
  grind

private theorem avoid_two (L R : List (Fin n)) (small : L.length + R.length + 2 < n)
    (x y : Fin n) : ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ L ∧ z ∉ R := by
  apply Classical.byContradiction
  intro fail
  have sub : List.finRange n ⊆ x :: y :: (L ++ R) := by
    intro z _
    by_cases zx : z = x
    · simp [zx]
    by_cases zy : z = y
    · simp [zy]
    by_cases zl : z ∈ L
    · simp [zl]
    have zr : z ∈ R := Classical.byContradiction fun h => fail ⟨z,zx,zy,zl,h⟩
    simp [zr]
  have count := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_cons,List.length_append,List.length_finRange] at count
  omega

/-- Extend a duplicate-free list of legal first choices up to size j
if necessary, leaving at least j+1 vertices for the other direction. -/
private theorem fill_first (hn : 2*j+3 ≤ n) (bad : List (Fin n)) (cap : bad.length ≤ n-(j+3))
    (cover : ∀ z, z ≠ x → z ≠ y → ¬ (D x z ∧ D z y) → z ∈ bad)
    (A : List (Fin n)) (nd : A.Nodup) (size : A.length ≤ n-(j+3))
    (valid : ∀ z ∈ A, z ≠ x ∧ z ≠ y ∧ D x z ∧ D z y) :
    ∃ B : List (Fin n), A ⊆ B ∧ B.Nodup ∧ j ≤ B.length ∧ B.length ≤ n-(j+3) ∧
      ∀ z ∈ B, z ≠ x ∧ z ≠ y ∧ D x z ∧ D z y := by
  generalize eq : j - A.length = k
  induction k using Nat.strongRecOn generalizing A with
  | ind k ih =>
    by_cases enough : j ≤ A.length
    · exact ⟨A,fun _ h => h,nd,enough,size,valid⟩
    obtain ⟨z,zx,zy,fresh,free⟩ := avoid_two A bad (by omega) x y
    have pair : D x z ∧ D z y := Classical.byContradiction fun h => free (cover z zx zy h)
    have ext : ∀ a ∈ z :: A, a ≠ x ∧ a ≠ y ∧ D x a ∧ D a y := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact ⟨zx,zy,pair⟩
      · exact valid a mem
    have lt : j - (z :: A).length < k := by rw [List.length_cons]; omega
    obtain ⟨B,sub,rest⟩ := ih _ lt _ (List.nodup_cons.mpr ⟨fresh,nd⟩)
      (by rw [List.length_cons]; omega) ext rfl
    exact ⟨B,fun a ha => sub (by simp [ha]),rest⟩

/-- Assign each remaining vertex one of the two legal patterns through the
distinguished pair. Each class has enough vertices to survive the deletions
required by the pair extension argument. -/
theorem pattern_choice (hj : 4 ≤ j) (hn : 2*j+3 ≤ n) (hi : n ≤ 2*j+5) (d : Semicomplete D)
    (h : Strong D (2*j+1)) (_ne : x ≠ y)
    (legal : ∀ z, z ≠ x → z ≠ y → (D x z ∧ D z y) ∨ (D y z ∧ D z x)) :
    ∃ P : Fin n → Prop,
      (∀ z, z ≠ x → z ≠ y → ((P z → D x z ∧ D z y) ∧ (¬ P z → D y z ∧ D z x))) ∧
      (∀ r : List (Fin n), r.length < j → ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ P z) ∧
      (∀ r : List (Fin n), r.length < j+1 → ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ ¬ P z) := by
  obtain ⟨F,fsize,ff⟩ := forbidden_cover hj hi d h x y
  obtain ⟨G,gsize,gg⟩ := forbidden_cover hj hi d h y x
  let A := (List.finRange n).filter fun z => decide (z ≠ x ∧ z ≠ y ∧ ¬ (D y z ∧ D z x))
  have mem (z) : z ∈ A ↔ z ≠ x ∧ z ≠ y ∧ ¬ (D y z ∧ D z x) := by
    simp only [A,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have nd : A.Nodup := (List.nodup_finRange n).filter _
  have sub : A ⊆ G := by
    intro z hz
    obtain ⟨zx,zy,fail⟩ := (mem z).mp hz
    exact gg z zy zx fail
  have valid : ∀ z ∈ A, z ≠ x ∧ z ≠ y ∧ D x z ∧ D z y := by
    intro z hz
    obtain ⟨zx,zy,fail⟩ := (mem z).mp hz
    exact ⟨zx,zy,(legal z zx zy).resolve_right fail⟩
  obtain ⟨B,ab,distinct,lower,upper,good⟩ :=
    fill_first hn F fsize ff A nd (Nat.le_trans (nd.length_le_of_subset sub) gsize) valid
  refine ⟨fun z => z ∈ B,?_,?_,?_⟩
  · intro z zx zy
    refine ⟨fun hz => (good z hz).2.2,?_⟩
    exact fun hz => Classical.byContradiction fun fail => hz (ab ((mem z).mpr ⟨zx,zy,fail⟩))
  · intro r hr
    apply Classical.byContradiction
    intro fail
    have all : B ⊆ r := by
      intro z hz
      obtain ⟨zx,zy,_⟩ := good z hz
      exact Classical.byContradiction fun h' => fail ⟨z,zx,zy,h',hz⟩
    have := distinct.length_le_of_subset all
    omega
  · intro r hr
    exact avoid_two r B (by omega) x y

end Spanning
