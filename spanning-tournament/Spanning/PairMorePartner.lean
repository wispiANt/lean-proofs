module

public import Spanning.Partner
public import Spanning.MarkedBound

@[expose] public section
namespace Spanning.PairMore
open Classical
variable {n k : Nat} {D : Digraph n}

/-- The fixed vertex z can conflict only when y has the same forced
orientation towards z as x. That orientation excludes at most eight partners. -/
theorem avoid_double (hk : 18 ≤ k) (hn : n = 2*k+8)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (x z : Fin n) (load : loadAt D x ≤ 14) :
    ∃ y, x ≠ y ∧ (conflicts D x y).length ≤ 2 ∧ z ∉ conflicts D x y := by
  have hs : Strong D (2*(k-1)+1) := by rwa [show 2*(k-1)+1 = 2*k-1 by omega]
  have cap (w) : indeg (Forced D) w ≤ 8 := by
    have := forced_bound (r := k-1) d hs w
    omega
  have out (w) : indeg (rev (Forced D)) w ≤ 8 := by
    have le : indeg (rev (Forced D)) w ≤ n-(2*(k-1)+2) :=
      forced_bound (r := k-1) (D := rev D) ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩ (rev_strong hs) w
    omega
  obtain ⟨L,sz,cover⟩ : ∃ L : List (Fin n), L.length ≤ 8 ∧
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
  unfold loadAt at load
  omega


/-- An existing mark removes the need to pay for two new conflicts
once the order is large enough. -/
theorem choose (range : (n = 2*k+7 ∧ 15 ≤ k) ∨ (n = 2*k+8 ∧ 17 ≤ k))
    (d : Semicomplete D) (h : Strong D (2*k-1)) (x : Fin n)
    (rich : (n = 2*k+7 ∧ 16 ≤ k) ∨ (n = 2*k+8 ∧ 22 ≤ k) → loadAt D x + 2 ≤ 2*(n-2*k)) :
    ∃ y, x ≠ y ∧ (conflicts D x y).length ≤ 2 ∧
      (((n = 2*k+7 ∧ 16 ≤ k) ∨ (n = 2*k+8 ∧ 22 ≤ k)) → (conflicts D x y).length ≤ 1) := by
  by_cases high : (n = 2*k+7 ∧ 16 ≤ k) ∨ (n = 2*k+8 ∧ 22 ≤ k)
  · specialize rich high
    obtain ⟨y,ne,lt⟩ := partner (k := k) (by omega) d h x 2 (by
      change (n-2*k-1)*loadAt D x < 2*(n-1)
      rcases high with a|a
      · rw [show n-2*k-1 = 6 by omega]; omega
      rw [show n-2*k-1 = 7 by omega]; omega)
    exact ⟨y,ne,by omega,fun _ => by omega⟩
  have cap := load_bound (k := k) (by omega) d h x
  obtain ⟨y,ne,lt⟩ := partner (k := k) (by omega) d h x 3 (by
    change (n-2*k-1)*loadAt D x < 3*(n-1)
    rcases range with a|a
    · rw [show n-2*k-1 = 6 by omega]; omega
    rw [show n-2*k-1 = 7 by omega]; omega)
  exact ⟨y,ne,by omega,fun e => False.elim (high e)⟩

theorem load_le {m : Nat} (D : Digraph n) (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) (i : Fin m) :
    loadAt (fun u v => D (f u) (f v)) i ≤ loadAt D (f i) := by
  have row (G : Digraph n) : indeg (fun u v => G (f u) (f v)) i ≤ indeg G (f i) := by
    rw [indeg_eq_filter,indeg_eq_filter]
    let L := (List.finRange m).filter (fun j => decide (G (f j) (f i)))
    have nd : L.Nodup := (List.nodup_finRange _).filter _
    have simple : (L.map f).Nodup := nd.map f (fun a b ab e => ab (inj a b e))
    have sub : L.map f ⊆ (List.finRange n).filter (fun j => decide (G j (f i))) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hj).2⟩
    simpa only [List.length_map] using simple.length_le_of_subset sub
  exact Nat.add_le_add (row (rev (Forced D))) (row (Forced D))

end Spanning.PairMore
