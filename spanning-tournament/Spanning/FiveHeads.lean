module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T : Digraph n} {L : List (Fin n)}

private theorem cap_order {k : Nat} (t : Tournament T) (nd : L.Nodup)
    (cap : ∀ y ∈ L, entries T L y ≤ k) :
    L.length ≤ 2*k + 1 ∧ (L.length = 2*k + 1 → ∀ y ∈ L, entries T L y = k) := by
  have bound (R : List (Fin n)) (sub : R ⊆ L) :
      (R.map (entries T L)).sum ≤ k*R.length ∧
      ((R.map (entries T L)).sum = k*R.length → ∀ y ∈ R, entries T L y = k) := by
    induction R with
    | nil => simp
    | cons a r ih =>
      have small := cap a (sub (by simp))
      obtain ⟨le,eq⟩ := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.mem_cons]
      refine ⟨by omega,?_⟩
      rintro tight y (rfl|mem)
      · omega
      · exact eq (by omega) y mem
  obtain ⟨le,eq⟩ := bound L (fun _ e => e)
  have total := internal_count t nd
  constructor
  · apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_lt_mul_of_pos_right lt (show 0 < L.length by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
    omega
  · intro h
    apply eq
    have e : L.length * L.length = (2*k + 1) * L.length := congrArg (· * L.length) h
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at e
    omega

/-- A tournament on five or more vertices either has three predecessors
at a vertex, or is a regular tournament on exactly five vertices. -/
theorem five_heads (t : Tournament T) (nd : L.Nodup) (len : 5 ≤ L.length) :
    (∃ y ∈ L, ∃ b ∈ L, ∃ c ∈ L, ∃ d ∈ L, [b,c,d].Nodup ∧ T b y ∧ T c y ∧ T d y) ∨
    (L.length = 5 ∧ ∀ y ∈ L, ∃ b ∈ L, ∃ c ∈ L, b ≠ c ∧ T b y ∧ T c y) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  have row (y) (hy : y ∈ L) :
      entries T L y ≤ 2 ∧ (entries T L y = 2 →
        ∃ b ∈ L, ∃ c ∈ L, b ≠ c ∧ T b y ∧ T c y) := by
    let P := L.filter fun i => decide (T i y)
    have simple : P.Nodup := nd.filter _
    have mem (i) (hi : i ∈ P) : i ∈ L ∧ T i y :=
      ⟨(List.mem_filter.mp hi).1,of_decide_eq_true (List.mem_filter.mp hi).2⟩
    change P.length ≤ 2 ∧ (P.length = 2 → _)
    generalize P = Q at simple mem ⊢
    cases Q with
    | nil => simp
    | cons b r =>
      cases r with
      | nil => simp
      | cons c r =>
        obtain ⟨hb,eb⟩ := mem b (by simp)
        obtain ⟨hc,ec⟩ := mem c (by simp)
        obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp simple
        have bc : b ≠ c := fun e => fresh (List.mem_cons.mpr (.inl e))
        refine ⟨?_,fun _ => ⟨b,hb,c,hc,bc,eb,ec⟩⟩
        cases r with
        | nil => simp
        | cons d r =>
          obtain ⟨hd,ed⟩ := mem d (by simp)
          have bd : b ≠ d := fun e => fresh (by simp [e])
          have cd : c ≠ d := fun e => (List.nodup_cons.mp nd').1 (by simp [e])
          exact False.elim (no ⟨y,hy,b,hb,c,hc,d,hd,by simp [bc,bd,cd],eb,ec,ed⟩)
  obtain ⟨le,eq⟩ := cap_order t nd (fun y hy => (row y hy).1)
  have size : L.length = 5 := Nat.le_antisymm le len
  exact ⟨size,fun y hy => (row y hy).2 (eq size y hy)⟩

theorem few_wins {A : List (Fin n)} (t : Tournament T) (nd : A.Nodup)
    (low : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, T x y → T x z → y = z) :
    A.length ≤ 3 := by
  suffices cap : ∀ x ∈ A, entries (rev T) A x ≤ 1 from (cap_order (rev_tournament t) nd cap).1
  intro x hx
  let P := A.filter fun i => decide (rev T i x)
  have simple : P.Nodup := nd.filter _
  have mem (i) (hi : i ∈ P) : i ∈ A ∧ T x i :=
    ⟨(List.mem_filter.mp hi).1,of_decide_eq_true (List.mem_filter.mp hi).2⟩
  change P.length ≤ 1
  generalize P = Q at simple mem ⊢
  cases Q with
  | nil => simp
  | cons b r =>
    obtain ⟨hb,e⟩ := mem b (by simp)
    have sub : b :: r ⊆ [b] := by
      intro c hc
      obtain ⟨hl,f⟩ := mem c hc
      exact List.mem_singleton.mpr (low x hx c hl b hb f e)
    exact simple.length_le_of_subset sub

end Spanning
