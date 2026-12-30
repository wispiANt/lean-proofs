module

public import Spanning.UniformRows

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {D E : Digraph n} {P U B W : List (Fin n)}

/-- Twice the permanent indegree plus the number of incident digons. -/
noncomputable def weight (E : Digraph n) (i : Fin n) := indeg E i + indeg (Forced E) i

private theorem weight_internal (sc : Semicomplete E) (nu : U.Nodup) :
    (U.map (entries E U)).sum + (U.map (entries (Forced E) U)).sum + U.length =
      U.length*U.length := by
  have row (i) (hi : i ∈ U) :
      entries E U i + entries (rev (Forced E)) U i + 1 = U.length := by
    let L := U.filter fun j => decide (E j i)
    let M := U.filter fun j => decide (Forced E i j)
    have nd : (i :: (L ++ M)).Nodup := by
      refine List.nodup_cons.mpr ⟨by simp [L,M,Forced,sc.1],List.nodup_append.mpr
        ⟨nu.filter _,nu.filter _,?_⟩⟩
      intro j hj l hl e
      subst l
      have forced : Forced E i j := of_decide_eq_true (List.mem_filter.mp hl).2
      exact forced.2 (of_decide_eq_true (List.mem_filter.mp hj).2)
    have perm : (i :: (L ++ M)).Perm U := by
      apply (List.perm_ext_iff_of_nodup nd nu).mpr
      intro j
      simp only [L,M,List.mem_cons,List.mem_append,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro (rfl|p|p)
        · exact hi
        · exact p.1
        exact p.1
      intro hj
      by_cases ne : j = i
      · exact .inl ne
      by_cases e : E j i
      · exact .inr (.inl ⟨hj,e⟩)
      exact .inr (.inr ⟨hj,(sc.2 j i ne).resolve_left e,e⟩)
    have := perm.length_eq
    rw [List.length_cons,List.length_append] at this
    exact this
  have sum (L : List (Fin n)) (sub : L ⊆ U) :
      (L.map (entries E U)).sum + (L.map (entries (rev (Forced E)) U)).sum + L.length =
        U.length*L.length := by
    induction L with
    | nil => simp
    | cons i l ih =>
      have := row i (sub (List.mem_cons_self ..))
      have := ih (fun _ a => sub (List.mem_cons_of_mem _ a))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  rw [entries_swap (Forced E)]
  exact sum U (fun _ h => h)

private theorem exterior_row (E : Digraph n) (nu : U.Nodup) (i : Fin n) :
    entries E U i ≤ indeg E i ∧
    ((∃ j, j ∉ U ∧ E j i) → entries E U i + 1 ≤ indeg E i) := by
  rw [indeg_eq_filter]
  have sub : U.filter (fun j => decide (E j i)) ⊆
      (List.finRange n).filter (fun j => decide (E j i)) :=
    fun j hj => List.mem_filter.mpr ⟨List.mem_finRange j,(List.mem_filter.mp hj).2⟩
  refine ⟨List.Nodup.length_le_of_subset (nu.filter _) sub,?_⟩
  rintro ⟨j,ju,ji⟩
  have nd : (j :: U.filter (fun a => decide (E a i))).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ju],nu.filter _⟩
  apply nd.length_le_of_subset
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ji⟩
  exact sub m

/-- The retained exterior heads give an extra unit of weight each, or
two units if the separator is empty and all their entries are permanent. -/
private theorem large_cut (hk : 1 ≤ k) (sc : Semicomplete E) (h : Strong D (2*k-1))
    (nu : U.Nodup) (nb : B.Nodup) (bu : B ⊆ U) (big : 2*k ≤ U.length)
    (out : ∃ i, i ∉ U) (low : ∀ i ∈ B, weight E i < 2*k)
    (cap : ∀ i ∈ U, weight E i ≤ 2*k)
    (keep : ∀ i ∈ U, ∀ j, D j i → E j i)
    (force : W.length = 0 → ∀ i ∈ U, ∀ j, j ∉ U → D j i → Forced E j i) :
    B.length ≤ W.length := by
  let p (i) := decide (∃ j, j ∉ U ∧ D j i)
  let q (i) := decide (i ∈ B)
  let g := if W.length = 0 then 2 else 1
  have locals (i) (iu : i ∈ U) :
      entries E U i + entries (Forced E) U i + (if p i then g else 0) ≤ weight E i := by
    obtain ⟨a,b⟩ := exterior_row E nu i
    obtain ⟨c,d⟩ := exterior_row (Forced E) nu i
    unfold weight
    split
    · next pi =>
      obtain ⟨j,ju,ji⟩ : ∃ j, j ∉ U ∧ D j i := of_decide_eq_true pi
      have := b ⟨j,ju,keep i iu j ji⟩
      unfold g
      split
      · next empty =>
        have := d ⟨j,ju,force empty i iu j ju ji⟩
        omega
      omega
    omega
  have sum (L : List (Fin n)) (sub : L ⊆ U) :
      (L.map (entries E U)).sum + (L.map (entries (Forced E) U)).sum +
        g*(L.filter p).length + (L.filter q).length ≤ 2*k*L.length := by
    induction L with
    | nil => simp
    | cons i l ih =>
      have iu := sub (List.mem_cons_self ..)
      have row := locals i iu
      have := cap i iu
      have recs := ih (fun _ a => sub (List.mem_cons_of_mem _ a))
      have less : q i = true → weight E i < 2*k := fun e => low i (of_decide_eq_true e)
      by_cases a : p i = true <;> by_cases b : q i = true <;>
        simp [a,b,Nat.mul_succ] at row less ⊢ <;> omega
  have many : B.length ≤ (U.filter q).length :=
    nb.length_le_of_subset fun i ib => List.mem_filter.mpr ⟨bu ib,decide_eq_true ib⟩
  have hits : 2*k-1 ≤ (U.filter p).length := boundary_heads h nu (by omega) out
  have bound := sum U (fun _ h => h)
  have := weight_internal sc nu
  by_cases eq : U.length = 2*k
  · have sq : U.length*U.length = 2*k*U.length := congrArg (· * U.length) eq
    unfold g at bound
    split at bound <;> omega
  have ge := Nat.mul_le_mul_right U.length (show 2*k+1 ≤ U.length by omega)
  rw [Nat.add_mul,Nat.one_mul] at ge
  omega

/-- If a separating set is too short, deleting it together with U outside
the low terminals would leave no entry to any surviving low terminal.
Thus the internal weight count need only be used at order at least 2k. -/
theorem correction_cut (hk : 1 ≤ k) (sc : Semicomplete E)
    (d : Semicomplete D) (h : Strong D (2*k-1))
    (out : ∃ i, i ∉ P) (nb : B.Nodup)
    (low : ∀ i ∈ B, weight E i < 2*k)
    (keep : ∀ i ∈ P, ∀ j, D j i → E j i)
    (internal : ∀ i ∈ P, ∀ j, E j i → E i j → j ∈ P)
    (nw : W.Nodup) (nu : U.Nodup) (wp : W ⊆ P) (up : U ⊆ P)
    (bu : B ⊆ U) (cap : ∀ i ∈ U, weight E i ≤ 2*k)
    (cut : ∀ i ∈ U, i ∉ W → ∀ j ∈ P, E j i ∧ E i j → j ∈ U ∨ j ∈ W) :
    B.length ≤ W.length := by
  obtain ⟨x,xp⟩ := out
  have permanent (i) (iu : i ∈ U) (iw : i ∉ W) (j) (ju : j ∉ U) (jw : j ∉ W)
      (ji : D j i) : Forced E j i := by
    have e := keep i (up iu) j ji
    exact ⟨e,fun ij => (cut i iu iw j (internal i (up iu) j e ij) ⟨e,ij⟩).elim ju jw⟩
  by_cases big : 2*k ≤ U.length
  · apply large_cut hk sc h nu nb bu big ⟨x,fun xu => xp (up xu)⟩ low cap
      (fun i iu => keep i (up iu))
    intro empty i iu j ju ji
    have none (z) : z ∉ W := fun zw => Nat.not_lt_of_ge (Nat.le_of_eq empty) (List.length_pos_of_mem zw)
    exact permanent i iu (none _) j ju (none _) ji
  apply Nat.le_of_not_gt
  intro short
  let C := U.filter fun i => decide (i ∉ B)
  have mc (i) : i ∈ C ↔ i ∈ U ∧ i ∉ B := by simp [C]
  have nd : (B ++ C).Nodup := List.nodup_append.mpr
    ⟨nb,nu.filter _,fun i ib j jc e => ((mc j).mp jc).2 (e ▸ ib)⟩
  have len := nd.length_le_of_subset (l₂ := U) (fun i hi =>
    (List.mem_append.mp hi).elim (fun ib => bu ib) (fun ic => ((mc i).mp ic).1))
  rw [List.length_append] at len
  let S := W ++ C.filter fun i => decide (i ∉ W)
  have ns : S.Nodup := List.nodup_append.mpr
    ⟨nw, (show C.Nodup from nu.filter _).filter _,
      fun i iw j jc e => (show j ∉ W from of_decide_eq_true (List.mem_filter.mp jc).2) (e ▸ iw)⟩
  have ms (i) : i ∈ S ↔ i ∈ W ∨ (i ∈ U ∧ i ∉ B) := by
    simp only [S,List.mem_append,List.mem_filter,decide_eq_true_eq,mc]
    by_cases iw : i ∈ W <;> simp [iw]
  have small : S.length < 2*k-1 := by
    have := List.length_filter_le (fun i => decide (i ∉ W)) C
    unfold S
    rw [List.length_append]
    omega
  obtain ⟨y,yb,yw⟩ : ∃ i ∈ B, i ∉ W := by
    apply Classical.byContradiction
    intro no
    have bw : B ⊆ W := fun i ib => Classical.byContradiction fun iw => no ⟨i,ib,iw⟩
    exact Nat.not_le_of_lt short (nb.length_le_of_subset bw)
  have xs : x ∉ S := fun a => ((ms x).mp a).elim (fun xw => xp (wp xw)) (fun z => xp (up z.1))
  have ys : y ∉ S := fun a => ((ms y).mp a).elim yw (fun z => z.2 yb)
  obtain ⟨j,i,js,is',ju,iu',ji⟩ := (strong_iff_cuts.mp h).2 S ns small (fun i => i ∉ U)
    x y xs ys (fun xu => xp (up xu)) (fun outside => outside (bu yb))
  have iu := Classical.byContradiction iu'
  have ib : i ∈ B := Classical.byContradiction fun a => is' ((ms i).mpr (.inr ⟨iu,a⟩))
  have arc := permanent i iu (fun iw => is' ((ms i).mpr (.inl iw))) j ju
    (fun jw => js ((ms j).mpr (.inl jw))) ji
  have hit : 0 < indeg (Forced E) i := by
    rw [indeg_eq_filter]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true arc⟩)
  have lower : 2*k-1 ≤ indeg E i := by
    have deg := strong_indeg h d.1 i
    rw [indeg_eq_filter] at deg ⊢
    apply Nat.le_trans deg
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _)
    intro v hv
    exact List.mem_filter.mpr ⟨List.mem_finRange v,decide_eq_true
      (keep i (up iu) v (of_decide_eq_true (List.mem_filter.mp hv).2))⟩
  have := low i ib
  unfold weight at this
  omega

end Spanning.Euler
