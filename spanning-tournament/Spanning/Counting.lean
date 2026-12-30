module

public import Spanning.Boundary
public import Spanning.Internal

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {R : List (Fin n)}

/-- Count internal predecessors and external entries separately. -/
private theorem external_lower (d : Semicomplete D) (h : Strong D (2*k-1))
    (nd : R.Nodup) (keep : ∀ a b, a ∉ R → b ∈ R → D a b → T a b)
    (y : Fin n) (hy : y ∈ R) :
    entries T R y + 2*k ≤ indeg T y + R.length ∧
    entries T R y + (if ∃ x, x ∉ R ∧ D x y then 1 else 0) ≤ indeg T y := by
  let L := (List.finRange n).filter fun x => decide (x ∉ R ∧ D x y)
  have nl : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have ext (x) (hx : x ∈ L) : x ∉ R ∧ D x y :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have b : entries T R y + L.length ≤ indeg T y := by
    rw [indeg_eq_filter]
    unfold entries
    rw [← List.length_append]
    apply List.Nodup.length_le_of_subset
    · refine List.nodup_append.mpr ⟨nd.sublist List.filter_sublist,nl,?_⟩
      intro a ha c hc eq
      subst c
      exact (ext a hc).1 (List.mem_filter.mp ha).1
    · intro a ha
      refine List.mem_filter.mpr ⟨List.mem_finRange a,?_⟩
      rcases List.mem_append.mp ha with m|m
      · exact (List.mem_filter.mp m).2
      · exact decide_eq_true (keep a y (ext a m).1 hy (ext a m).2)
  constructor
  · let P := (List.finRange n).filter fun x => decide (D x y)
    have np : P.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    have nn : (y :: P).Nodup := List.nodup_cons.mpr ⟨by simp [P,d.1],np⟩
    have sub : y :: P ⊆ R ++ L := by
      intro x hx
      apply List.mem_append.mpr
      by_cases xr : x ∈ R
      · exact .inl xr
      have xp : x ∈ P := (List.mem_cons.mp hx).resolve_left fun eq => xr (eq ▸ hy)
      exact .inr (List.mem_filter.mpr ⟨List.mem_finRange x,
        decide_eq_true ⟨xr,of_decide_eq_true (List.mem_filter.mp xp).2⟩⟩)
    have bound := nn.length_le_of_subset sub
    rw [List.length_cons,List.length_append] at bound
    have p : 2*k-1 ≤ P.length := by
      have := strong_indeg h d.1 y
      rwa [indeg_eq_filter] at this
    omega
  · split
    · next hit =>
        obtain ⟨x,hx,e⟩ := hit
        have m : x ∈ L := List.mem_filter.mpr ⟨List.mem_finRange x,decide_eq_true ⟨hx,e⟩⟩
        have := List.length_pos_of_mem m
        omega
    · omega

private theorem sum_lower (d : Semicomplete D) (h : Strong D (2*k-1))
    (nd : R.Nodup) (keep : ∀ a b, a ∉ R → b ∈ R → D a b → T a b)
    (L : List (Fin n)) (sub : L ⊆ R) :
    (L.map (entries T R)).sum + 2*k * L.length ≤
      (L.map (indeg T)).sum + R.length * L.length ∧
    (L.map (entries T R)).sum +
      (L.filter (fun y => decide (∃ x, x ∉ R ∧ D x y))).length ≤ (L.map (indeg T)).sum := by
  induction L with
  | nil => simp
  | cons y l ih =>
    obtain ⟨i,j⟩ := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    obtain ⟨a,b⟩ := external_lower d h nd keep y (sub (by simp))
    by_cases hit : ∃ x, x ∉ R ∧ D x y <;> simp [hit,Nat.mul_succ] at b ⊢ <;> omega

/-- A set retaining every available entry has average indegree at least k.
At size 2k the internal count is short by k, so count distinct heads. -/
theorem retained_average (hk : 1 ≤ k) (hn : 2*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (t : Tournament T)
    (nd : R.Nodup) (keep : ∀ a b, a ∉ R → b ∈ R → D a b → T a b) :
    k * R.length ≤ (R.map (indeg T)).sum := by
  obtain ⟨small,large⟩ := sum_lower d h nd keep R (fun _ h => h)
  have cnt := internal_count t nd
  rw [Nat.mul_assoc] at small
  by_cases lt : R.length < 2*k
  · have z := Nat.mul_le_mul_right R.length (show R.length + 1 ≤ 2*k by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2] at z
    omega
  by_cases gt : 2*k < R.length
  · have z := Nat.mul_le_mul_right R.length (show 2*k + 1 ≤ R.length by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2] at z
    omega
  have ext : ∃ x, x ∉ R := by
    apply Classical.byContradiction
    intro no
    have sub : List.finRange n ⊆ R := fun x _ => Classical.byContradiction fun hx => no ⟨x,hx⟩
    have := (List.nodup_finRange n).length_le_of_subset sub
    rw [List.length_finRange] at this
    omega
  have heads := boundary_heads h nd (by omega) ext
  have z := congrArg (fun r => r * R.length) (show R.length = 2*k by omega)
  change R.length * R.length = 2*k * R.length at z
  rw [Nat.mul_assoc] at z
  omega

end Spanning
