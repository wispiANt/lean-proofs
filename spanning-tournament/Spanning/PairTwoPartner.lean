module

public import Spanning.Partner

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D : Digraph n}

/-- The fixed vertex z can conflict only when y has the same forced
orientation towards z as x. That orientation excludes at most seven partners. -/
theorem partner_skip (hk : 16 ≤ k) (hn : n = 2*k+7)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (x z : Fin n) :
    ∃ y, x ≠ y ∧ (conflicts D x y).length ≤ 2 ∧ z ∉ conflicts D x y := by
  have hs : Strong D (2*(k-1)+1) := by rwa [show 2*(k-1)+1 = 2*k-1 by omega]
  have cap (w) : indeg (Forced D) w ≤ 7 := by
    have := forced_bound (r := k-1) d hs w
    omega
  have out (w) : indeg (rev (Forced D)) w ≤ 7 := by
    have le : indeg (rev (Forced D)) w ≤ n-(2*(k-1)+2) :=
      forced_bound (r := k-1) (D := rev D) ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩ (rev_strong hs) w
    omega
  obtain ⟨L,sz,cover⟩ : ∃ L : List (Fin n), L.length ≤ 7 ∧
      ∀ y, z ∈ conflicts D x y → y ∈ L := by
    by_cases e : Forced D x z
    · have size := cap z
      rw [indeg_eq_filter] at size
      refine ⟨_,size,?_⟩
      intro y mem
      have yz := ((conflict_mem.mp mem).resolve_right (fun a => e.2 a.1.1)).2
      exact List.mem_filter.mpr ⟨List.mem_finRange y,decide_eq_true yz⟩
    have size := out z
    rw [indeg_eq_filter] at size
    refine ⟨_,size,?_⟩
    intro y mem
    have zy := ((conflict_mem.mp mem).resolve_left (fun a => e a.1)).2
    exact List.mem_filter.mpr ⟨List.mem_finRange y,decide_eq_true zy⟩
  apply Classical.byContradiction
  intro no
  let f := witnesses (Forced D) x
  let skip := fun y => decide (y ∈ L)
  have lower (y) (ne : x ≠ y) (ok : y ∉ L) : 3 ≤ f y := by
    have gt : ¬ (conflicts D x y).length ≤ 2 :=
      fun le => no ⟨y,ne,le,fun a => ok (cover y a)⟩
    rw [conflicts,List.length_append] at gt
    exact Nat.lt_of_not_le gt
  have sum (R : List (Fin n)) (nr : R.Nodup) :
      3 * R.length + (if x ∈ R then f x else 3) ≤
        (R.map f).sum + 3 + 3*(R.filter skip).length := by
    induction R with
    | nil => simp
    | cons i r ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nr
      specialize ih tail
      by_cases eq : x = i
      · subst i
        simp only [fresh,ite_false] at ih
        cases e : skip x <;> simp [e] <;> omega
      by_cases ok : i ∈ L
      · simp [skip,ok,eq] at ih ⊢
        omega
      have := lower i eq ok
      simp [skip,ok,eq] at ih ⊢
      omega
  have lb := sum _ (List.nodup_finRange n)
  have nd : ((List.finRange n).filter skip).Nodup := (List.nodup_finRange n).filter _
  have count := nd.length_le_of_subset (l₂ := L) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  simp only [List.length_finRange,List.mem_finRange,ite_true,f,witness_diagonal] at lb
  have := witness_total cap out x
  have := cap x
  have := out x
  omega

end Spanning
