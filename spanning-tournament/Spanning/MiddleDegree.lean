module

public import Spanning.MiddleArithmetic
public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D T : Digraph n} {R C : List (Fin n)}

/-- Each vertex of a shore of size r has at least 2k-r predecessors
across the cut, provided all available entries are retained. -/
private theorem across (d : Semicomplete D) (h : Strong D (2*k-1))
    (cover : ∀ x, x ∈ R ∨ x ∈ C)
    (keep : ∀ x y, x ∈ C → y ∈ R → D x y → T x y) :
    2*k*R.length ≤ R.length*R.length + (R.map (entries T C)).sum := by
  have row (y) (hy : y ∈ R) : 2*k ≤ R.length + entries T C y := by
    let P := (List.finRange n).filter fun x => decide (D x y)
    have nd : (y :: P).Nodup :=
      List.nodup_cons.mpr ⟨by simp [P,d.1],(List.nodup_finRange n).filter _⟩
    have sub : y :: P ⊆ R ++ C.filter (fun x => decide (T x y)) := by
      intro x hx
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hx with rfl|e
      · exact .inl hy
      rcases cover x with xr|xc
      · exact .inl xr
      have arc : D x y := of_decide_eq_true (List.mem_filter.mp e).2
      exact .inr (List.mem_filter.mpr ⟨xc,decide_eq_true (keep x y xc hy arc)⟩)
    have bound := nd.length_le_of_subset sub
    rw [List.length_cons,List.length_append] at bound
    have deg : 2*k-1 ≤ P.length := by
      have := strong_indeg h d.1 y
      rw [indeg_eq_filter] at this
      exact this
    unfold entries
    omega
  suffices total : ∀ l : List (Fin n), l ⊆ R →
      2*k*l.length ≤ R.length*l.length + (l.map (entries T C)).sum from total R (fun _ e => e)
  intro l sub
  induction l with
  | nil => simp
  | cons a l ih =>
    have := row a (sub (by simp))
    have := ih (fun _ e => sub (List.mem_cons.mpr (.inr e)))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem cross_sum (T : Digraph n) (R C : List (Fin n)) :
    (R.map (entries T C)).sum = (C.map (entries (rev T) R)).sum := by
  have expand (U : Digraph n) (l : List (Fin n)) :
      entries U l = fun y => (l.map fun x => if U x y then 1 else 0).sum := by
    funext y
    unfold entries
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases e : U a y <;> simp [e,ih,Nat.add_comm]
  rw [expand,expand]
  exact swap_sum R C (fun y x => if T x y then 1 else 0)

private theorem extended_indeg {l : Nat} (pk : 4*l+1 ≤ k) (lo : 2*(k+l)+1 ≤ n) (hi : n+4*l+1 ≤ 4*k)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (x : Fin n) :
    k+l ≤ indeg T x := by
  apply Nat.le_of_not_lt
  intro low
  obtain ⟨R,nd,keep,lt⟩ := low_set m low
  let C := (List.finRange n).filter fun i => decide (i ∉ R)
  have mem (i) : i ∈ C ↔ i ∉ R := by simp [C,List.mem_finRange]
  have cover (i) : i ∈ R ∨ i ∈ C := by rw [mem]; exact Classical.em _
  have full : (R ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨nd,(List.nodup_finRange n).filter _,?_⟩
    intro a ha b hb eq
    exact (mem b).mp hb (eq ▸ ha)
  have size : R.length + C.length = n := by
    have a := full.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    have b := (List.nodup_finRange n).length_le_of_subset (l₂ := R ++ C)
      (fun i _ => List.mem_append.mpr (cover i))
    simp only [List.length_append,List.length_finRange] at a b
    omega
  have count : (R.map (entries T R)).sum + (R.map (entries T C)).sum ≤
      (R.map (indeg T)).sum := by
    rw [← sum_add]
    have row (i) : entries T R i + entries T C i ≤ indeg T i := by
      rw [indeg_eq_filter]
      unfold entries
      rw [← List.length_append,← List.filter_append]
      apply List.Nodup.length_le_of_subset (full.filter _)
      intro y e
      exact List.mem_filter.mpr ⟨List.mem_finRange y,(List.mem_filter.mp e).2⟩
    suffices aux : ∀ l : List (Fin n), (l.map fun i => entries T R i + entries T C i).sum ≤
        (l.map (indeg T)).sum from aux R
    intro l
    induction l with
    | nil => simp
    | cons a l ih => exact Nat.add_le_add (row a) ih
  have int := internal_count m.1 nd
  have first := across (T := T) d h cover (fun a b ha => keep a b ((mem a).mp ha))
  have second := across (T := rev T) (D := rev D) ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩
    (rev_strong h) (fun i => (cover i).symm) (fun a b ha hb => keep b a ((mem b).mp hb) ha)
  rw [← cross_sum] at second
  have lower : 2*k ≤ R.length + 2*l := by
    apply Nat.le_of_not_lt
    intro bad
    have z := Nat.mul_le_mul_right R.length (show R.length + 2*l + 1 ≤ 2*k by omega)
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at z lt first
    omega
  have upper : R.length ≤ 2*(k+l) := by
    apply Nat.le_of_not_lt
    intro bad
    have z := Nat.mul_le_mul_right R.length (show 2*(k+l)+1 ≤ R.length by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at z
    omega
  have := extended_arithmetic pk lo hi size lower upper
  omega

/-- An increment l is valid when both endpoint counts are large enough.
The order can exceed 3k by as much as k-4l-1. -/
theorem extended_degree {l : Nat} (pk : 4*l+1 ≤ k) (lo : 2*(k+l)+1 ≤ n)
    (hi : n+4*l+1 ≤ 4*k)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) :
    ∀ x, k+l ≤ indeg T x ∧ k+l ≤ indeg (rev T) x :=
  fun x => ⟨extended_indeg pk lo hi d h m x,
    extended_indeg (D := rev D) pk lo hi ⟨d.1,fun a b ne => (d.2 a b ne).symm⟩
      (rev_strong h) (rev_minimum m) x⟩

/-- Raising the semidegree target by l is valid up to 3k vertices as
soon as the order permits it and 4l < k. -/
theorem interval_degree {l : Nat} (pk : 4*l+1 ≤ k) (lo : 2*(k+l)+1 ≤ n) (hi : n ≤ 3*k)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) :
    ∀ x, k+l ≤ indeg T x ∧ k+l ≤ indeg (rev T) x :=
  extended_degree pk lo (by omega) d h m

theorem middle_degree (hk : 8 ≤ k) (lo : 5*k ≤ 2*n) (hi : n ≤ 3*k)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) :
    ∀ x, k+(k-1)/4 ≤ indeg T x ∧ k+(k-1)/4 ≤ indeg (rev T) x :=
  interval_degree (by omega) (by omega) hi d h m

end Spanning
