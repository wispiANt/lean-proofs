module

public import Spanning.FiveSideRepair
public import Spanning.UniformRows

@[expose] public section
namespace Spanning.Seventeen
open Classical
variable {n : Nat} {T D : Digraph n} {A B C F H X Y R : List (Fin n)}

set_option maxHeartbeats 750000 in
theorem forced_sizes {l h u c r f j e : Nat} (pos : 1 ≤ l)
    (counts : ScoreBounds 1 17 5 l h u c r f j e) :
    l = 1 ∧ h = 5 ∧ u = 17 ∧ f = 13 ∧ j = 17 ∧
      ((c = 10 ∧ r = 32) ∨ (c = 11 ∧ r = 33)) := by
  obtain ⟨size,lower,small,lh,ha,fl,ju,jl,zero,localBound,total⟩ := counts
  have sum := cancel_source size ha total
  clear total
  have := tangent u 17
  have := tangent (u+c) 28
  by_cases eq : r = 32
  · have ge : 2*c ≤ max ((2*17-r)*c) (c-(r-(2*17-1))) := by
      rw [eq]
      exact Nat.le_max_left _ _
    omega
  have := Nat.le_max_right ((2*17-r)*c) (c-(r-(2*17-1)))
  omega

theorem sat {f g : Fin n → Nat} (S : List (Fin n)) (cap : ∀ i ∈ S, f i ≤ g i) :
    (S.map f).sum ≤ (S.map g).sum ∧
    ((S.map g).sum ≤ (S.map f).sum → ∀ i ∈ S, f i = g i) := by
  induction S with
  | nil => simp
  | cons i s ih =>
    obtain ⟨a,b⟩ := ih fun j h => cap j (List.mem_cons_of_mem _ h)
    have := cap i (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro big j hj
    rcases List.mem_cons.mp hj with rfl|h
    · omega
    exact b (by omega) j h

theorem sum_cap (S : List (Fin n)) (f : Fin n → Nat) (a : Nat) :
    (S.map (fun i => f i + a)).sum = (S.map f).sum + a*S.length := by
  induction S with
  | nil => simp
  | cons i s ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]; omega

theorem sum_flat (S : List (Fin n)) (a : Nat) :
    (S.map (fun _ => a)).sum = a*S.length := by
  induction S with
  | nil => simp
  | cons i s ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]; omega

theorem all_mem (na : A.Nodup) (_nb : B.Nodup) (ab : A ⊆ B) (len : A.length = B.length) :
    B ⊆ A := by
  intro i ib
  apply Classical.byContradiction
  intro no
  have nd := List.nodup_cons.mpr ⟨no,na⟩
  have := nd.length_le_of_subset (l₂ := B) fun j hj =>
    (List.mem_cons.mp hj).elim (fun e => e.symm ▸ ib) (fun e => ab e)
  rw [List.length_cons] at this
  omega

theorem score_b (nr : R.Nodup) (_nb : B.Nodup) (nf : F.Nodup) (fb : F ⊆ B)
    (mb : ∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y)
    (mc : ∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y)
    (hit : ∀ i ∈ B, ∃ j ∈ Y, j ∉ B ∧ T j i)
    (strict : ∀ i ∈ F, 2 ≤ entries T Y i → indeg T i ≤ 17)
    (cap : ∀ i ∈ R, entries T R i + 34 ≤ indeg T i + R.length)
    (ub : ∀ i ∈ R, indeg T i ≤ 18)
    (eq : X.length = 5) (lc : C.length = 11) (lr : R.length = 33)
    (lb : B.length = 17) (lf : F.length = 13) :
    (B.map (entries T R)).sum ≤ 276 ∧
      (276 ≤ (B.map (entries T R)).sum →
        ∀ i ∈ B, 2 ≤ entries T Y i → entries T R i + 1 = indeg T i) := by
  let g := fun i => if i ∈ F then 16 else 17
  have row (i) (ib : i ∈ B) : entries T R i ≤ g i := by
    have ir := ((mb i).mp ib).1
    have := cap i ir
    have := ub i ir
    unfold g
    split
    · next fi =>
      by_cases big : 2 ≤ entries T Y i
      · have := strict i fi big
        omega
      obtain ⟨z,zy,zb,zi⟩ := hit i ib
      have small : entries T R i ≤ X.length + C.length := by
        unfold entries
        rw [← List.length_append]
        apply List.Nodup.length_le_of_subset (nr.filter _)
        intro j hj
        obtain ⟨jr,ji⟩ := List.mem_filter.mp hj
        apply List.mem_append.mpr
        apply or_iff_not_imp_left.mpr
        intro jx
        refine (mc j).mpr ⟨jr,jx,?_⟩
        intro jy
        have ne : z ≠ j := fun e => zb (e.symm ▸ (mb j).mpr ⟨jr,jy⟩)
        have nd : [z,j].Nodup := by simp [ne]
        apply big
        apply nd.length_le_of_subset
        intro a ha
        rcases List.mem_cons.mp ha with rfl|p
        · exact List.mem_filter.mpr ⟨zy,decide_eq_true zi⟩
        obtain rfl := List.mem_singleton.mp p
        exact List.mem_filter.mpr ⟨jy,ji⟩
      omega
    omega
  let p := fun i => decide (i ∈ F)
  have count (L : List (Fin n)) : (L.map g).sum + (L.filter p).length = 17*L.length := by
    induction L with
    | nil => simp
    | cons i s ih =>
      by_cases fi : i ∈ F <;> simp [g,p,fi,Nat.mul_succ] at ih ⊢ <;> omega
  have many : F.length ≤ (B.filter p).length :=
    nf.length_le_of_subset fun i fi => List.mem_filter.mpr ⟨fb fi,decide_eq_true fi⟩
  have := count B
  obtain ⟨le,sat'⟩ := sat B row
  refine ⟨by omega,?_⟩
  intro full i ib big
  have same := sat' (by omega) i ib
  have := cap i ((mb i).mp ib).1
  have := ub i ((mb i).mp ib).1
  unfold g at same
  split at same
  · next fi => have := strict i fi big; omega
  omega

end Spanning.Seventeen
