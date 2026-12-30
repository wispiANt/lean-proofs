module

public import Spanning.Mark

@[expose] public section
namespace Spanning.Short

variable {n : Nat}

private theorem split_sum (M : Fin n → Nat) (C L : List (Fin n)) :
    let A := L.filter fun i => decide (i ∉ C)
    let B := L.filter fun i => decide (i ∈ C)
    A.length + B.length = L.length ∧ (L.map M).sum = (A.map M).sum + (B.map M).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases h : i ∈ C <;> simp [h] at ih ⊢ <;> omega

private theorem sums_eq (M N : Fin n → Nat) (L : List (Fin n))
    (eq : ∀ i ∈ L, M i = N i) : (L.map M).sum = (L.map N).sum :=
  congrArg List.sum (List.map_congr_left eq)

private theorem sums_const (M : Fin n → Nat) (L : List (Fin n)) (a : Nat)
    (eq : ∀ i ∈ L, M i = a) : (L.map M).sum = a * L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,eq i (List.mem_cons_self ..),
      ih (fun _ h => eq _ (List.mem_cons_of_mem _ h)),Nat.add_comm]

private theorem sums_plus (M N : Fin n → Nat) (L : List (Fin n))
    (eq : ∀ i ∈ L, N i = M i + 1) : (L.map N).sum = (L.map M).sum + L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      eq i (List.mem_cons_self ..),ih (fun _ h => eq _ (List.mem_cons_of_mem _ h))]
    omega

private theorem sums_one_extra (N : Fin n → Nat) (L : List (Fin n)) (nd : L.Nodup)
    (x : Fin n) (eq : ∀ i ∈ L, N i = if i = x then 2 else 1) :
    (L.map N).sum ≤ L.length + 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨fresh,nl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,List.length_cons,eq i (List.mem_cons_self ..)]
    by_cases e : i = x
    · subst i
      have val (j) (hj : j ∈ L) : N j = 1 := by
        have ne : j ≠ x := fun h => fresh (h ▸ hj)
        simp [eq _ (List.mem_cons_of_mem _ hj),ne]
      rw [sums_const N L 1 val]
      simp
      omega
    specialize ih nl (fun _ h => eq _ (List.mem_cons_of_mem _ h))
    rw [ite_eq_right e]
    omega

private theorem choose_bump (M : Fin n → Nat) (C : List (Fin n)) (nd : C.Nodup)
    (small : C.length ≤ 4) (zero : C.length=4 → ∀ i, M i=0) :
    ∃ (N : Fin n → Nat) (W : List (Fin n)), (∀ i ∈ C, M i + 1 ≤ N i) ∧
      (∀ i, i ∉ C → N i = M i) ∧ W.length ≤ 2 ∧ (C.length=4 → W.length=0) ∧
      (∀ i ∈ C, N i < 2 → i ∈ W) ∧
      ((∀ i ∈ C, N i = M i + 1) ∨
       (C.length = 4 ∧ ∀ i ∈ C, N i = 2) ∨
       (C.length = 3 ∧ ∃ x, ∀ i ∈ C, N i = if i = x then 2 else 1)) := by
  by_cases four : C.length = 4
  · refine ⟨fun i => if i ∈ C then 2 else M i, [],?_,?_,by simp,fun _ => rfl,?_,
      .inr (.inl ⟨four,?_⟩)⟩
    all_goals intros; simp_all [zero four]
  let F (i) := if i ∈ C then M i + 1 else M i
  have on (i) (ic : i ∈ C) : F i = M i+1 := by simp [F,ic]
  have base : ∀ i ∈ C, M i+1 ≤ F i := fun i h => Nat.le_of_eq (on i h).symm
  have off (i) (ic : i ∉ C) : F i = M i := by simp [F,ic]
  by_cases three : C.length = 3
  case neg =>
    exact ⟨F,C,base,off,by omega,fun h => (four h).elim,fun _ h _ => h,.inl on⟩
  by_cases existsPos : ∃ x ∈ C, 0 < M x
  · obtain ⟨x,hx,px⟩ := existsPos
    refine ⟨F,C.erase x,base,off,by rw [List.length_erase_of_mem hx]; omega,
      fun h => (four h).elim,?_,.inl on⟩
    intro i hi low
    rw [on _ hi] at low
    apply nd.mem_erase_iff.mpr
    exact ⟨fun e => by subst i; omega,hi⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < C.length by omega)
  refine ⟨fun i => if i ∈ C then (if i = x then 2 else 1) else M i,C.erase x,?_,?_,
    by rw [List.length_erase_of_mem hx]; omega,fun h => (four h).elim,?_,
    .inr (.inr ⟨three,x,fun i h => by simp [h]⟩)⟩
  · intro i hi
    have no : ¬ 0 < M i := fun h => existsPos ⟨i,hi,h⟩
    simp only [hi,ite_true]
    split <;> omega
  · intro i hi
    simp [hi]
  intro i hi low
  exact nd.mem_erase_iff.mpr ⟨fun e => by subst i; simp [hx] at low,hi⟩

/-- Raise each conflicting requirement by one. If three zero requirements
conflict, strengthen one of them. Four conflicts require strengthening all. -/
theorem bump (M : Fin n → Nat) (C : List (Fin n)) (nd : C.Nodup)
    (small : C.length ≤ 4) (zero : C.length=4 → ∀ i, M i=0) :
    ∃ N : Fin n → Nat, (∀ i, M i ≤ N i) ∧ (∀ i ∈ C, M i + 1 ≤ N i) ∧
      (∀ i, i ∉ C → N i = M i) ∧
      (∃ W : List (Fin n), W.length ≤ 2 ∧ (C.length=4 → W.length=0) ∧
        ∀ i ∈ C, N i < 2 → i ∈ W) ∧
      ∀ L : List (Fin n), L.Nodup →
        ((∀ i ∈ L, N i ≤ 1) → (L.map N).sum ≤ (L.map M).sum + 2) ∧
        ((L.map N).sum ≤ (L.map M).sum + min L.length C.length ∨
         (C.length = 4 ∧ (L.map N).sum ≤ 2 * min L.length C.length) ∨
         (C.length = 3 ∧ ∃ j : Nat, j ≤ 3 ∧ j ≤ L.length ∧ 1 ≤ j ∧
           ∃ A : List (Fin n), A ⊆ L ∧ A.Nodup ∧ A.length+j=L.length ∧
             (L.map N).sum ≤ (A.map M).sum+j+1)) := by
  obtain ⟨N,W,inc,off,lw,four,weak,kinds⟩ := choose_bump M C nd small zero
  refine ⟨N,?_,inc,off,⟨W,lw,four,weak⟩,?_⟩
  · intro i
    by_cases ic : i ∈ C
    · have := inc i ic
      omega
    exact Nat.le_of_eq (off i ic).symm
  intro L nl
  let A := L.filter fun i => decide (i ∉ C)
  let B := L.filter fun i => decide (i ∈ C)
  have na : A.Nodup := nl.filter _
  have nb : B.Nodup := nl.filter _
  have al : A ⊆ L := List.filter_sublist.subset
  have bl : B ⊆ L := List.filter_sublist.subset
  have bc : B ⊆ C := fun {_} h => of_decide_eq_true (List.mem_filter.mp h).2
  have sz := nb.length_le_of_subset bc
  have same : (A.map N).sum = (A.map M).sum :=
    sums_eq N M A (fun i h => off i (of_decide_eq_true (List.mem_filter.mp h).2))
  have len : A.length+B.length=L.length := (split_sum M C L).1
  have sumM : (L.map M).sum = (A.map M).sum + (B.map M).sum := (split_sum M C L).2
  have sumN : (L.map N).sum = (A.map M).sum + (B.map N).sum := by
    rw [← same]
    exact (split_sum N C L).2
  constructor
  · intro ones
    have bw : B ⊆ W := fun {i} h => weak i (bc h) (Nat.lt_succ_of_le (ones i (bl h)))
    have le := nb.length_le_of_subset bw
    have val (i) (h : i ∈ B) : N i = 1 := by
      have := inc i (bc h)
      have := ones i (bl h)
      omega
    rw [sumN,sums_const N B 1 val]
    omega
  rcases kinds with all|⟨lc,strong⟩|⟨lc,x,single⟩
  · left
    rw [sumN,sums_plus M N B (fun i h => all i (bc h))]
    omega
  · right; left
    refine ⟨lc,?_⟩
    rw [sumN,sums_const M A 0 (fun i _ => zero lc i),
      sums_const N B 2 (fun i h => strong i (bc h))]
    omega
  by_cases empty : B.length = 0
  · left
    have z : (B.map N).sum = 0 := by rw [List.eq_nil_of_length_eq_zero empty]; rfl
    omega
  have one := sums_one_extra N B nb x (fun i h => single i (bc h))
  exact .inr (.inr ⟨lc,B.length,by omega,by omega,by omega,A,al,na,len,by omega⟩)

end Spanning.Short
