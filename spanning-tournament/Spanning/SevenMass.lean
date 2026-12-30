module

public import Spanning.Internal

@[expose] public section
namespace Spanning
open Classical
variable {n a : Nat} {T : Digraph n} {Y R F H : List (Fin n)}

/-- Count internal arcs of R and one further arc at each marked entry head. -/
private theorem incoming (nr : R.Nodup) (ry : R ⊆ Y)
    (hit : ∀ i ∈ H, ∃ j ∈ Y, j ∉ R ∧ T j i) (L : List (Fin n)) :
    (L.map (entries T R)).sum + (L.filter fun i => decide (i ∈ H)).length ≤
      (L.map (entries T Y)).sum := by
  induction L with
  | nil => simp
  | cons i l ih =>
    let B := R.filter fun u => decide (T u i)
    let C := Y.filter fun u => decide (T u i)
    have nd : B.Nodup := nr.filter _
    have sub : B ⊆ C := by
      intro u hu
      obtain ⟨ur,e⟩ := List.mem_filter.mp hu
      exact List.mem_filter.mpr ⟨ry ur,e⟩
    by_cases hi : i ∈ H
    · obtain ⟨v,vy,vr,e⟩ := hit i hi
      have fresh : v ∉ B := fun b => vr (List.mem_filter.mp b).1
      have ext : v :: B ⊆ C := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|b
        · exact List.mem_filter.mpr ⟨vy,decide_eq_true e⟩
        · exact sub b
      have gain : entries T R i + 1 ≤ entries T Y i :=
        (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset ext
      simp [hi]
      omega
    · have mono : entries T R i ≤ entries T Y i := nd.length_le_of_subset sub
      simp [hi]
      omega

/-- Each member of F saves one unit. If the budget is attained then none
can save a second unit. -/
private theorem budget (cap : ∀ i ∈ R, a + entries T Y i ≤ 8)
    (low : ∀ i ∈ F, a + entries T Y i ≤ 7)
    (L : List (Fin n)) (sub : L ⊆ R) :
    a * L.length + (L.map (entries T Y)).sum + (L.filter fun i => decide (i ∈ F)).length ≤
      8 * L.length ∧
    (a * L.length + (L.map (entries T Y)).sum + (L.filter fun i => decide (i ∈ F)).length =
      8 * L.length → ∀ i ∈ L, i ∈ F → a + entries T Y i = 7) := by
  induction L with
  | nil => simp
  | cons i l ih =>
    obtain ⟨le,sat⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have bound := cap i (sub (by simp))
    by_cases hi : i ∈ F
    · have := low i hi
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,hi,
        decide_true,ite_true,Nat.mul_succ]
      refine ⟨by omega,?_⟩
      intro eq v hv fv
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      · exact sat (by omega) v h fv
    · simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,hi,
        decide_false,Bool.false_eq_true,ite_false,Nat.mul_succ]
      refine ⟨by omega,?_⟩
      intro eq v hv fv
      rcases List.mem_cons.mp hv with rfl|h
      · exact False.elim (hi fv)
      · exact sat (by omega) v h fv

private theorem marked (L : List (Fin n)) (nd : L.Nodup) (sub : L ⊆ R) :
    L.length ≤ (R.filter fun y => decide (y ∈ L)).length :=
  nd.length_le_of_subset fun _ h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩

/-- The size alternatives force equality both in the head count and
in the tighter degree bounds on the original heads. -/
theorem seven_mass (t : Tournament T) (nr : R.Nodup) (nf : F.Nodup)
    (nh : H.Nodup) (ry : R ⊆ Y) (fr : F ⊆ R) (hr : H ⊆ R)
    (cases : (a = 3 ∧ 7 ≤ F.length) ∨ (a = 4 ∧ 5 ≤ F.length))
    (cap : ∀ i ∈ R, a + entries T Y i ≤ 8)
    (low : ∀ i ∈ F, a + entries T Y i ≤ 7)
    (hit : ∀ i ∈ H, ∃ j ∈ Y, j ∉ R ∧ T j i)
    (cover : R.length ≥ 14 ∨ (a=3 ∧ H.length ≥ 7) ∨ (a=4 ∧ H.length ≥ 5)) :
    ((a = 3 ∧ R.length = 7 ∧ H.length = 7) ∨ (a = 4 ∧ R.length = 5 ∧ H.length = 5)) ∧
    ∀ i ∈ F, a + entries T Y i = 7 := by
  have count := internal_count t nr
  have lo := nf.length_le_of_subset fr
  have mf := marked F nf fr
  have mh := marked H nh hr
  have inc := incoming nr ry hit R
  obtain ⟨le,sat⟩ := budget cap low R (fun _ h => h)
  have exactSize : (a = 3 ∧ R.length = 7) ∨ (a = 4 ∧ R.length = 5) := by
    have small : R.length < 14 := by
      apply Nat.lt_of_not_ge
      intro large
      have prod := Nat.mul_le_mul_right R.length large
      rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩
    · left
      refine ⟨rfl,Nat.le_antisymm ?_ (by omega)⟩
      apply Nat.le_of_not_lt
      intro large
      have prod := Nat.mul_le_mul_right (R.length - 7) (show 8 ≤ R.length by omega)
      simp only [Nat.mul_sub] at prod
      rw [Nat.mul_comm R.length 7] at prod
      omega
    · right
      refine ⟨rfl,Nat.le_antisymm ?_ (by omega)⟩
      apply Nat.le_of_not_lt
      intro large
      have prod := Nat.mul_le_mul_right (R.length - 5) (show 6 ≤ R.length by omega)
      simp only [Nat.mul_sub] at prod
      rw [Nat.mul_comm R.length 5] at prod
      omega
  rcases exactSize with ⟨rfl,e⟩|⟨rfl,e⟩ <;> rw [e] at count <;>
    exact ⟨by omega,fun i hi => sat (by omega) i (fr hi) hi⟩

end Spanning
