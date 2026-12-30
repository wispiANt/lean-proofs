module

public import Spanning.Mark

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D : Digraph n} {x y : Fin n} {E : Fin n → Prop}

/-- The vertices that cannot be placed on u → z → v lie in the union
of the forced predecessors of u and the forced successors of v. -/
private theorem forbidden_cover (hk : 8 ≤ k) (hi : n+4 ≤ 3*k) (d : Semicomplete D)
    (h : Strong D (2*k-1))
    (u v : Fin n) :
    ∃ bad : List (Fin n), bad.length ≤ n-(k+4) ∧
      ∀ z, z ≠ u → z ≠ v → ¬ (D u z ∧ D z v) → z ∈ bad := by
  have rd : Semicomplete (rev D) := ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩
  rw [show 2*k-1 = 2*(k-1)+1 by omega] at h
  have inCap := forced_bound (r := k-1) d h u
  have outCap := forced_bound (r := k-1) rd (rev_strong h) v
  rw [indeg_eq_filter] at inCap outCap
  let L := (List.finRange n).filter fun z => decide (Forced D z u)
  let R := (List.finRange n).filter fun z => decide (Forced (rev D) z v)
  have l : L.length ≤ n-(2*(k-1)+2) := inCap
  have r : R.length ≤ n-(2*(k-1)+2) := outCap
  refine ⟨L ++ R,by rw [List.length_append]; omega,?_⟩
  intro z zu zv fail
  have := d.2 z u zu
  have := d.2 z v zv
  simp [L,R,List.mem_finRange,Forced,rev]
  grind

private theorem avoid_mark (single : ∀ i j, E i → E j → i = j)
    (L R : List (Fin n)) (small : L.length + R.length + 3 < n) (x y : Fin n) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ L ∧ ¬ E z ∧ z ∉ R := by
  obtain ⟨v,mark⟩ : ∃ v, ∀ z, E z → z = v := by
    by_cases marked : ∃ z, E z
    · obtain ⟨v,hv⟩ := marked
      exact ⟨v,fun z hz => single z v hz hv⟩
    exact ⟨x,fun z hz => False.elim (marked ⟨z,hz⟩)⟩
  apply Classical.byContradiction
  intro fail
  have sub : List.finRange n ⊆ x :: y :: v :: (L ++ R) := by
    intro z _
    by_cases zx : z = x
    · simp [zx]
    by_cases zy : z = y
    · simp [zy]
    by_cases zl : z ∈ L
    · simp [zl]
    by_cases ez : E z
    · simp [mark z ez]
    have zr : z ∈ R := Classical.byContradiction fun h => fail ⟨z,zx,zy,zl,ez,h⟩
    simp [zr]
  have count := (List.nodup_finRange n).length_le_of_subset sub
  simp only [List.length_cons,List.length_append,List.length_finRange] at count
  omega

/-- Extend a duplicate-free list of legal first choices up to size k
if necessary, leaving at least k+1 unmarked vertices for the other direction. -/
private theorem fill_first (hn : 2*k+4 ≤ n) (single : ∀ i j, E i → E j → i = j)
    (bad : List (Fin n)) (cap : bad.length ≤ n-(k+4))
    (cover : ∀ z, z ≠ x → z ≠ y → ¬ (D x z ∧ D z y) → z ∈ bad)
    (A : List (Fin n)) (nd : A.Nodup) (size : A.length ≤ n-(k+4))
    (valid : ∀ z ∈ A, z ≠ x ∧ z ≠ y ∧ ¬ E z ∧ D x z ∧ D z y) :
    ∃ B : List (Fin n), A ⊆ B ∧ B.Nodup ∧ k ≤ B.length ∧ B.length ≤ n-(k+4) ∧
      ∀ z ∈ B, z ≠ x ∧ z ≠ y ∧ ¬ E z ∧ D x z ∧ D z y := by
  generalize eq : k - A.length = j
  induction j using Nat.strongRecOn generalizing A with
  | ind j ih =>
    by_cases enough : k ≤ A.length
    · exact ⟨A,fun _ h => h,nd,enough,size,valid⟩
    obtain ⟨z,zx,zy,fresh,ez,free⟩ := avoid_mark single A bad (by omega) x y
    have pair : D x z ∧ D z y := Classical.byContradiction fun h => free (cover z zx zy h)
    have ext : ∀ a ∈ z :: A, a ≠ x ∧ a ≠ y ∧ ¬ E a ∧ D x a ∧ D a y := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact ⟨zx,zy,ez,pair⟩
      · exact valid a mem
    have lt : k - (z :: A).length < j := by rw [List.length_cons]; omega
    obtain ⟨B,sub,rest⟩ := ih _ lt _ (List.nodup_cons.mpr ⟨fresh,nd⟩)
      (by rw [List.length_cons]; omega) ext rfl
    exact ⟨B,fun a ha => sub (by simp [ha]),rest⟩

/-- Reserve k and k+1 distinct unmarked intermediate vertices for the
two alternating paths. Each direction excludes at most 2(n−2k) choices. -/
theorem marked_choice (hk : 8 ≤ k) (hn : 2*k+4 ≤ n) (hi : n+4 ≤ 3*k)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (_ne : x ≠ y)
    (single : ∀ i j, E i → E j → i = j) (legal : CompatibleOff D x y E) :
    ∃ P : Fin n → Prop,
      (∀ z, z ≠ x → z ≠ y → ¬ E z →
        ((P z → D x z ∧ D z y) ∧ (¬ P z → D y z ∧ D z x))) ∧
      (∀ r : List (Fin n), r.length < k → ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ ¬ E z ∧ P z) ∧
      (∀ r : List (Fin n), r.length ≤ k → ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ r ∧ ¬ E z ∧ ¬ P z) := by
  obtain ⟨F,fsize,ff⟩ := forbidden_cover hk hi d h x y
  obtain ⟨G,gsize,gg⟩ := forbidden_cover hk hi d h y x
  let A := (List.finRange n).filter fun z => decide (z ≠ x ∧ z ≠ y ∧ ¬ E z ∧ ¬ (D y z ∧ D z x))
  have mem (z) : z ∈ A ↔ z ≠ x ∧ z ≠ y ∧ ¬ E z ∧ ¬ (D y z ∧ D z x) := by
    simp only [A,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have nd : A.Nodup := (List.nodup_finRange n).filter _
  have sub : A ⊆ G := by
    intro z hz
    obtain ⟨zx,zy,ez,fail⟩ := (mem z).mp hz
    exact gg z zy zx fail
  have valid : ∀ z ∈ A, z ≠ x ∧ z ≠ y ∧ ¬ E z ∧ D x z ∧ D z y := by
    intro z hz
    obtain ⟨zx,zy,ez,fail⟩ := (mem z).mp hz
    exact ⟨zx,zy,ez,(legal z zx zy ez).resolve_right fail⟩
  obtain ⟨B,ab,distinct,lower,upper,good⟩ :=
    fill_first hn single F fsize ff A nd (Nat.le_trans (nd.length_le_of_subset sub) gsize) valid
  refine ⟨fun z => z ∈ B,?_,?_,?_⟩
  · intro z zx zy ez
    refine ⟨fun hz => (good z hz).2.2.2,?_⟩
    exact fun hz => Classical.byContradiction fun fail => hz (ab ((mem z).mpr ⟨zx,zy,ez,fail⟩))
  · intro r hr
    apply Classical.byContradiction
    intro fail
    have all : B ⊆ r := by
      intro z hz
      obtain ⟨zx,zy,ez,_⟩ := good z hz
      exact Classical.byContradiction fun h' => fail ⟨z,zx,zy,h',ez,hz⟩
    have := distinct.length_le_of_subset all
    omega
  · intro r hr
    exact avoid_mark single r B (by omega) x y

end Spanning
