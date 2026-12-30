module

public import Spanning.EulerCorrection

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k d : Nat} {D : Digraph n}

theorem weight_dual (sc : Semicomplete D) (i : Fin n) :
    indeg D i + indeg (Forced (rev D)) i + 1 = n := by
  have eq (L : List (Fin n)) (nd : L.Nodup) :
      entries D L i + entries (Forced (rev D)) L i + (if i ∈ L then 1 else 0) = L.length := by
    induction L with
    | nil => simp [entries]
    | cons j L ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
      specialize ih nd
      by_cases e : i = j
      · subst j
        simp [entries,Forced,rev,sc.1,fresh] at ih ⊢
        omega
      have := sc.2 j i (Ne.symm e)
      by_cases ji : D j i
      · simp [entries,Forced,rev,ji,e] at ih ⊢
        omega
      have ij := this.resolve_left ji
      simp [entries,Forced,rev,ji,e,ij] at ih ⊢
      omega
  have := eq _ (List.nodup_finRange n)
  simp only [List.length_finRange,List.mem_finRange,ite_true] at this
  rw [indeg_eq_filter,indeg_eq_filter]
  exact this

theorem rev_sc (sc : Semicomplete D) : Semicomplete (rev D) :=
  ⟨sc.1,fun i j ne => (sc.2 i j ne).symm⟩

theorem weights_sum (sc : Semicomplete D) (i : Fin n) :
    weight D i + weight (rev D) i + 2 = 2*n := by
  have h := weight_dual sc i
  have h' : indeg (rev D) i + indeg (Forced D) i + 1 = n := weight_dual (rev_sc sc) i
  unfold weight
  omega

private theorem total (sc : Semicomplete D) :
    ((List.finRange n).map (weight D)).sum + n = n*n := by
  have eq (L : List (Fin n)) :
      (L.map (weight D)).sum + L.length + (L.map (indeg (rev (Forced D)))).sum =
      n*L.length + (L.map (indeg (Forced D))).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have row : indeg D i + indeg (rev (Forced D)) i + 1 = n := weight_dual sc i
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      unfold weight at *
      omega
  have e := eq (List.finRange n)
  rw [List.length_finRange,← indeg_sum_rev] at e
  omega

/-- The vertices able to donate one unit of incoming weight outnumber
the deficient vertices and are too numerous to be separated from them. -/
theorem short_surplus (hk : 1 ≤ k) (hd : 3 ≤ d) (small : 2*d < k)
    (hn : n = 2*k+d) (sc : Semicomplete D) (h : Strong D (2*k-1)) :
    let R := (List.finRange n).filter fun i => decide (2*k < weight D i)
    let B := (List.finRange n).filter fun i => decide (weight D i < 2*k)
    B.length ≤ R.length ∧ d+1 ≤ R.length := by
  let r := fun i => decide (2*k < weight D i)
  let b := fun i => decide (weight D i < 2*k)
  have sum (L : List (Fin n)) :
      (L.map (weight D)).sum + L.length + d*(L.filter b).length ≤ n*L.length + d*(L.filter r).length ∧
      (L.map (weight D)).sum ≤ 2*k*L.length + (2*d)*(L.filter r).length := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have height := weights_sum sc i
      have lb : 2*k-1 ≤ weight (rev D) i :=
        Nat.le_trans (strong_indeg (rev_strong h) sc.1 i) (Nat.le_add_right _ _)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      by_cases ri : 2*k < weight D i <;> by_cases bi : weight D i < 2*k <;>
        simp only [r,b,ri,bi,decide_true,decide_false,List.filter_cons_of_pos,
          List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true,List.length_cons,
          Nat.mul_succ] at ih ⊢ <;> omega
  have ⟨u,v⟩ := sum (List.finRange n)
  rw [List.length_finRange] at u v
  have t := total sc
  have first := Nat.le_of_mul_le_mul_left (show d*((List.finRange n).filter b).length ≤
    d*((List.finRange n).filter r).length by omega) (by omega : 0 < d)
  refine ⟨first,?_⟩
  have sq : n*n = 2*k*n+d*n := by rw [← Nat.add_mul,← hn]
  have big : n ≤ 1+2*((List.finRange n).filter r).length + 2*((List.finRange n).filter r).length := by
    have aux : 2*n ≤ d*n := Nat.le_trans (Nat.le_refl _) (Nat.mul_le_mul_right n (by omega))
    rw [Nat.mul_assoc 2 d] at v
    have cmp : d*n ≤ d*(4*((List.finRange n).filter r).length) := by
      rw [Nat.mul_left_comm d 4]
      omega
    have := Nat.le_of_mul_le_mul_left cmp (by omega : 0 < d)
    omega
  change d+1 ≤ ((List.finRange n).filter r).length
  omega

end Spanning.Euler
