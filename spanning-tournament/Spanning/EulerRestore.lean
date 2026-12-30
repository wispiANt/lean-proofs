module

public import Spanning.GeneralCentre

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k m K : Nat} {T U D : Digraph n} {P X Y : List (Fin n)}

/-- Only pairs wholly inside P may have changed. -/
def Local (T U : Digraph n) (P : List (Fin n)) : Prop :=
  ∀ i j, U i j → T i j ∨ (i ∈ P ∧ j ∈ P)

/-- No small source contained in P witnesses a bad cut. -/
def Expands (k m : Nat) (P : List (Fin n)) (T : Digraph n) : Prop :=
  ∀ X Y, Bad k T X Y → X ⊆ P → X.length ≤ m → False

theorem cut_degree (t : Tournament T) (b : Bad k T X Y) (i) (hi : i ∈ X) :
    indeg T i + 2 ≤ k + X.length := by
  have le : Y.length ≤ indeg (rev T) i := by
    rw [indeg_eq_filter]
    exact b.ny.length_le_of_subset fun j hj =>
      List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true (b.cross i hi j hj)⟩
  have := indeg_add_rev t i
  have := b.size
  have := i.isLt
  omega

theorem Local.outside (l : Local T U P) (t : Tournament T) (u : Tournament U)
    (j) (hj : j ∉ P) : indeg U j = indeg T j := by
  have same (i) : U i j ↔ T i j := by
    constructor
    · exact fun e => (l i j e).resolve_right (fun h => hj h.2)
    intro e
    apply (u.1.2 i j (fun eq => t.1.1 j (eq ▸ e))).resolve_right
    intro r
    exact t.2 _ _ e ((l j i r).resolve_right (fun h => hj h.1))
  simp only [indeg,same]

private theorem row (U T : Digraph n) {A : List (Fin n)} (nd : A.Nodup)
    (i : Fin n) (ext : ∀ j, j ∉ A → U j i → T j i) :
    indeg U i + entries T A i ≤ indeg T i + entries U A i := by
  let B := (List.finRange n).filter fun j => decide (j ∉ A ∧ U j i)
  have mb (j) : j ∈ B ↔ j ∉ A ∧ U j i := by simp [B]
  have top : indeg U i ≤ entries U A i + B.length := by
    rw [indeg_eq_filter]
    unfold entries
    rw [← List.length_append]
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _)
    intro j hj
    have e : U j i := of_decide_eq_true (List.mem_filter.mp hj).2
    apply List.mem_append.mpr
    by_cases a : j ∈ A
    · exact .inl (List.mem_filter.mpr ⟨a,decide_eq_true e⟩)
    exact .inr ((mb j).mpr ⟨a,e⟩)
  have lower : entries T A i + B.length ≤ indeg T i := by
    rw [indeg_eq_filter]
    unfold entries
    rw [← List.length_append]
    apply List.Nodup.length_le_of_subset
    · exact List.nodup_append.mpr ⟨nd.filter _,(List.nodup_finRange n).filter _,
        fun j hj p hp e => ((mb p).mp hp).1 (e ▸ (List.mem_filter.mp hj).1)⟩
    intro j hj
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange j,?_⟩
    rcases List.mem_append.mp hj with h|h
    · exact (List.mem_filter.mp h).2
    exact decide_eq_true (ext j ((mb j).mp h).1 ((mb j).mp h).2)
  omega

/-- If all changes entering a set have been undone, its indegree sum cannot
increase. Internal pairs contribute the same amount in both tournaments. -/
private theorem no_surplus (t : Tournament T) (u : Tournament U) (nd : P.Nodup)
    (ext : ∀ i ∈ P, ∀ j, j ∉ P → U j i → T j i)
    (ge : ∀ i ∈ P, indeg T i ≤ indeg U i) (x) (hx : x ∈ P) :
    indeg U x ≤ indeg T x := by
  have rows (A : List (Fin n)) (ap : A ⊆ P) :
      (A.map (entries T P)).sum ≤ (A.map (entries U P)).sum ∧
      (x ∈ A → indeg U x + (A.map (entries T P)).sum ≤ indeg T x + (A.map (entries U P)).sum) := by
    induction A with
    | nil => simp
    | cons i A ih =>
      have ip : i ∈ P := ap (by simp)
      have := row U T nd i (ext i ip)
      have := ge i ip
      obtain ⟨le,lt⟩ := ih (fun _ h => ap (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      refine ⟨by omega,?_⟩
      rintro (rfl|h)
      · omega
      have := lt h
      omega
  have := (rows P (fun _ h => h)).2 hx
  have := internal_count t nd
  have := internal_count u nd
  omega

/-- Restore the cap by strict descent in the degree potential while preserving expansion.
Only allow reversals whose old head has already reached the cap. -/
theorem restore (t : Tournament T) (s : Subgraph T D) (cap : ∀ i ∈ P, indeg T i ≤ K)
    (bound : k+m ≤ K+1) (u : Tournament U) (su : Subgraph U D)
    (l : Local T U P) (good : Expands k m P U) :
    ∃ V, Tournament V ∧ Subgraph V D ∧ Local T V P ∧ Expands k m P V ∧
      ∀ i ∈ P, indeg V i ≤ K := by
  generalize eq : potential U = a
  induction a using Nat.strongRecOn generalizing U with
  | ind a ih =>
    by_cases done : ∀ i ∈ P, indeg U i ≤ K
    · exact ⟨U,u,su,l,good,done⟩
    obtain ⟨y,yp,high⟩ : ∃ y ∈ P, K < indeg U y := by
      apply Classical.byContradiction
      intro fail
      exact done (fun i hi => Nat.le_of_not_gt fun gt => fail ⟨i,hi,gt⟩)
    let G : Digraph n := fun i j => U i j ∨ (T i j ∧ K ≤ indeg U i)
    let seen := fun i => ∃ x, indeg U x < K ∧ Reach (Flex U G) [] x i
    have path : seen y := by
      apply Classical.byContradiction
      intro miss
      let R := (List.finRange n).filter fun i => decide (i ∈ P ∧ ¬ seen i)
      have nr : R.Nodup := (List.nodup_finRange n).filter _
      have mr (i) : i ∈ R ↔ i ∈ P ∧ ¬ seen i := by simp [R]
      have ge (i) (hi : i ∈ R) : K ≤ indeg U i := Nat.le_of_not_gt
        fun low => ((mr i).mp hi).2 ⟨i,low,.refl (by simp)⟩
      have ext (i) (hi : i ∈ R) (j) (hj : j ∉ R) (e : U j i) : T j i := by
        apply Classical.byContradiction
        intro ne
        have jp := ((l j i e).resolve_left ne).1
        obtain ⟨x,hx,p⟩ : seen j := Classical.byContradiction
          fun no => hj ((mr j).mpr ⟨jp,no⟩)
        have ij := (t.1.2 j i (fun r => u.1.1 i (r ▸ e))).resolve_left ne
        exact ((mr i).mp hi).2 ⟨x,hx,.step p ⟨e,.inr ⟨ij,ge i hi⟩⟩ (by simp)⟩
      have := no_surplus t u nr ext (fun i h => Nat.le_trans (cap i ((mr i).mp h).1) (ge i h))
        y ((mr y).mpr ⟨yp,miss⟩)
      have := cap y yp
      omega
    obtain ⟨x,low,p⟩ := path
    have sg : Subgraph U G := fun _ _ e => .inl e
    obtain ⟨V,v,sv,tr⟩ := reverse_path u sg p (by intro e; subst y; omega)
    have lt := transfer_potential tr
    refine ih (potential V) (by omega) v ?_ ?_ ?_ rfl
    · intro i j e
      exact (sv i j e).elim (su i j) (fun z => s i j z.1)
    · intro i j e
      exact (sv i j e).elim (l i j) (fun z => .inl z.1)
    intro X Y b sub small
    apply good X Y _ sub small
    refine ⟨b.nx,b.ny,b.lx,b.ly,b.size,?_⟩
    intro i hi j hj
    rcases sv i j (b.cross i hi j hj) with e|⟨_,big⟩
    · exact e
    have := cut_degree v b i hi
    by_cases ix : i = x
    · subst i
      omega
    by_cases iy : i = y
    · subst i
      have := tr.2.2.1
      omega
    have := tr.2.2.2 i ix iy
    omega

end Spanning.Euler
