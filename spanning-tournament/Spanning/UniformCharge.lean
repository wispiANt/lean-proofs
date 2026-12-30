module

public import Spanning.UniformRows

@[expose] public section
namespace Spanning
open Classical
variable {n k K : Nat} {D T : Digraph n} {R X Z W U F : List (Fin n)}

theorem uniform_w (hk : 1 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (t : Tournament T) (nr : R.Nodup) (nx : X.Nodup) (xr : X ⊆ R)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ K) (wr : W ⊆ R)
    (forced : ∀ i ∈ W, ∀ x ∈ X, Forced D i x) :
    (W.map (entries T R)).sum + (2*k + X.length)*W.length ≤ (K+R.length)*W.length := by
  induction W with
  | nil => simp
  | cons i l ih =>
    have hi : i ∈ R := wr (by simp)
    have row := (retained_row hk d h t nr nx xr closed i hi).1
    have eq : entries (rev (Forced D)) X i = X.length := by
      unfold entries rev
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (forced i (by simp) x hx))]
    have := cap i hi
    specialize ih (fun _ e => wr (List.mem_cons_of_mem _ e))
      (fun j hj => forced j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Every forced exit to Z is charged at its tail in U. A head of a
flexible cross arc saves a further unit. -/
theorem uniform_y (hk : 1 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (t : Tournament T) (nr : R.Nodup) (nz : Z.Nodup) (zr : Z ⊆ R)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ K) (ur : U ⊆ R)
    (nf : F.Nodup) (fu : F ⊆ U) (large : k ≤ F.length) (low : ∀ i ∈ F, indeg T i < K) :
    (U.map (entries T R)).sum + 2*k*U.length + (Z.map (entries (Forced D) U)).sum + k ≤
      (K+R.length)*U.length := by
  rw [entries_swap (Forced D)]
  have count (L : List (Fin n)) (sub : L ⊆ R) :
      (L.map (entries T R)).sum + 2*k*L.length + (L.map (entries (rev (Forced D)) Z)).sum +
      (L.filter fun i => decide (i ∈ F)).length ≤ (K+R.length)*L.length := by
    induction L with
    | nil => simp
    | cons i l ih =>
      have hi : i ∈ R := sub (by simp)
      have row := (retained_row hk d h t nr nz zr closed i hi).1
      specialize ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      by_cases mem : i ∈ F
      · have := low i mem
        simp only [List.map_cons,List.sum_cons,List.filter_cons,mem,decide_true,
          ite_true,List.length_cons,Nat.mul_succ]
        omega
      have := cap i hi
      simp only [List.map_cons,List.sum_cons,List.filter_cons,mem,decide_false,
        Bool.false_eq_true,ite_false,List.length_cons,Nat.mul_succ]
      omega
  have le : F.length ≤ (U.filter fun i => decide (i ∈ F)).length :=
    nf.length_le_of_subset (fun i hi => List.mem_filter.mpr ⟨fu hi,decide_eq_true hi⟩)
  have := count U ur
  omega

end Spanning
