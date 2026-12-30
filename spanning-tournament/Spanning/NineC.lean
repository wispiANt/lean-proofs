module

public import Spanning.SelectEdge

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D T : Digraph n} {R C : List (Fin n)}

/-- At least (2*k) − |R| predecessors of each vertex in R
must come from outside R by flexible closure. -/
private theorem block_row (d : Semicomplete D) (h : Strong D (2*k-1)) (t : Tournament T)
    (nr : R.Nodup) (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (x) (hx : x ∈ R) :
    entries T R x + ((2*k) - R.length) ≤ indeg T x ∧
    ((∃ y, y ∉ R ∧ D y x) → entries T R x + 1 ≤ indeg T x) := by
  let P := (List.finRange n).filter fun y => decide (D y x)
  let L := P.filter fun y => decide (y ∉ R)
  have np : P.Nodup := (List.nodup_finRange n).filter _
  have nl : L.Nodup := np.filter _
  have deg : (2*k-1) ≤ P.length := by
    have := strong_indeg h d.1 x
    rw [indeg_eq_filter] at this
    exact this
  have nd : (x :: P).Nodup := List.nodup_cons.mpr ⟨by simp [P,d.1],np⟩
  have sub : x :: P ⊆ R ++ L := by
    intro y hy
    apply List.mem_append.mpr
    rcases List.mem_cons.mp hy with rfl|p
    · exact .inl hx
    by_cases yr : y ∈ R
    · exact .inl yr
    exact .inr (List.mem_filter.mpr ⟨p,decide_eq_true yr⟩)
  have count := nd.length_le_of_subset sub
  rw [List.length_cons,List.length_append] at count
  have cost : entries T R x + L.length ≤ indeg T x := by
    unfold entries
    rw [indeg_eq_filter,← List.length_append]
    apply List.Nodup.length_le_of_subset
    · refine List.nodup_append.mpr ⟨nr.filter _,nl,?_⟩
      intro i hi j hj eq
      subst j
      have out : i ∉ R := of_decide_eq_true (List.mem_filter.mp hj).2
      exact out (List.mem_filter.mp hi).1
    intro y hy
    refine List.mem_filter.mpr ⟨List.mem_finRange y,?_⟩
    rcases List.mem_append.mp hy with loc|ext
    · exact (List.mem_filter.mp loc).2
    obtain ⟨p,out⟩ := List.mem_filter.mp ext
    have yr : y ∉ R := of_decide_eq_true out
    have e : D y x := of_decide_eq_true (List.mem_filter.mp p).2
    have ne : y ≠ x := fun eq => d.1 x (eq ▸ e)
    exact decide_eq_true ((t.1.2 y x ne).resolve_right fun xy => yr (closed x hx y ⟨xy,e⟩))
  refine ⟨by omega,?_⟩
  rintro ⟨y,yr,e⟩
  have yl : y ∈ L := by simp [L,P,List.mem_finRange,yr,e]
  have := List.length_pos_of_mem yl
  omega

/-- Charging every vertex of C for its external entries gives two
bounds. The connectivity bound also applies when R has at least (2*k) vertices. -/
theorem block_c (hk : 9 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (big : (2*k+4) ≤ n)
    (nr : R.Nodup) (nc : C.Nodup) (cr : C ⊆ R)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (cap : ∀ i ∈ R, indeg T i ≤ (k+1))
    (low : ∃ i ∈ R, indeg T i ≤ k) :
    (C.map (entries T R)).sum + max (((2*k)-R.length)*C.length) (C.length - (R.length-(2*k-1))) ≤
      (k+1)*C.length ∧ (2*k-2) ≤ R.length := by
  obtain ⟨v,hv,small⟩ := low
  let P := fun x => decide (∃ y, y ∉ R ∧ D y x)
  have row := block_row d h m.1 nr closed
  have charge (L : List (Fin n)) (sub : L ⊆ R) :
      (L.map (entries T R)).sum + ((2*k)-R.length)*L.length ≤ (k+1)*L.length ∧
      (L.map (entries T R)).sum + (L.filter P).length ≤ (k+1)*L.length ∧
      (v ∈ L → (L.map (entries T R)).sum + ((2*k)-R.length)*L.length < (k+1)*L.length) := by
    induction L with
    | nil => simp
    | cons a l ih =>
      obtain ⟨one,two⟩ := row a (sub (by simp))
      have le := cap a (sub (by simp))
      obtain ⟨low,ext,strict⟩ := ih (fun _ e => sub (List.mem_cons.mpr (.inr e)))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      refine ⟨by omega,?_,?_⟩
      · by_cases hit : P a = true
        · have := two (of_decide_eq_true hit)
          simp [hit]
          omega
        · simp [hit]
          omega
      · intro e
        rcases List.mem_cons.mp e with rfl|e
        · omega
        · have := strict e
          omega
  have size : (2*k-2) ≤ R.length ∧ R.length ≤ (2*k+3) := by
    have bound := (charge R (fun _ e => e)).2.2 hv
    have count := internal_count m.1 nr
    have upper : R.length + 2*((2*k)-R.length) < (2*k+3) := by
      apply Nat.lt_of_not_le
      intro bad
      have := Nat.mul_le_mul_right R.length bad
      rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc] at this
      rw [Nat.add_mul k 1,Nat.one_mul] at bound
      omega
    omega
  refine ⟨?_,size.1⟩
  obtain ⟨low,ext,_⟩ := charge C cr
  by_cases large : (2*k-1) ≤ R.length
  · have outside : ∃ y, y ∉ R := by
      apply Classical.byContradiction
      intro no
      have sub : List.finRange n ⊆ R :=
        fun y _ => Classical.byContradiction fun yr => no ⟨y,yr⟩
      have := (List.nodup_finRange n).length_le_of_subset sub
      rw [List.length_finRange] at this
      omega
    have heads : (2*k-1) ≤ (R.filter P).length := boundary_heads h nr large outside
    have sub : C.filter (fun x => !P x) ⊆ R.filter (fun x => !P x) := by
      intro x hx
      obtain ⟨xc,p⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨cr xc,p⟩
    have nd : (C.filter (fun x => !P x)).Nodup := nc.filter _
    have bound := nd.length_le_of_subset sub
    have splitC := (List.filter_append_perm P C).length_eq
    have splitR := (List.filter_append_perm P R).length_eq
    rw [List.length_append] at splitC splitR
    omega
  · have := Nat.mul_le_mul_right C.length (show 1 ≤ (2*k)-R.length by omega)
    omega

end Spanning
