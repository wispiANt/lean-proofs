module

public import Spanning.EulerLocal
public import Spanning.EulerFailure
public import Spanning.EulerPartition
public import Spanning.EulerMass

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {P X : List (Fin n)} {D : Digraph n} {I R : TokenEdges n}

theorem local_count (sc : Semicomplete D) (nx : X.Nodup)
    (degree : ∀ i ∈ X, 2*k-2 ≤ indeg D i)
    (lo : 3 ≤ X.length) (hi : X.length ≤ k)
    (few : (locked D X).length ≤ k-1)
    (si : SimpleInternal Prod.fst (X.map some) I)
    (ins : ∀ x ∈ ends I, x.1 ∈ X.map some ∧ x.2 ∈ X.map some)
    (inc : ∀ i j, (some i,some j) ∈ ends I ↔ i ∈ X ∧ j ∈ X ∧ digons D j i)
    (ne : (ends R).Nodup)
    (ex : ∀ i j, (some i,some j) ∈ ends R ↔ i ∈ X ∧ j ∉ X ∧ digons D j i) :
    2^saving k X.length * pairSum (R++I)
      (charge Prod.fst (tokenHalf D P) (X.map some) (flag D X k)) ≤
        2^loss k X.length * 2^(R++I).length := by
  obtain ⟨u,missing,mass⟩ := exterior_mass sc nx degree hi few ex inc
  rw [sum_local,Nat.mul_comm,Nat.mul_comm (2^loss k X.length),List.length_append]
  have fail (s t) (pos : 0 < localTest D P X k I s t) : Fails D X k s := by
    obtain ⟨sub,_,bad⟩ := local_pos pos
    exact bad.of_append (fun x hx => (ins _ (sub hx)).2)
  by_cases three : X.length = 3
  · simp only [saving,loss,three,ite_true,Nat.pow_zero,Nat.mul_one]
    rw [three,hitSizes_eq_free] at mass
    rw [three] at missing
    apply triple_count (u := u) (L := (locked D X).length) (realFree D X)
      Prod.snd (fun _ => False) si (some_nodup nx) (by simp [three])
      (by omega) few (by omega) ne (by omega) _ local_small local_fixed
    exact fun s t _ pos => (fail s t pos).triple nx three ex
  simp only [saving,loss,ite_eq_right three]
  apply large_count (u := u) (L := (locked D X).length) R I (X := X.map some)
    (List.length_map some) (by omega) hi few missing si (some_nodup nx)
    (belongs X) (groups D X) ((List.nodup_finRange n).filter _) (apart X)
    (fun j _ => group_size X ne j) mass local_small local_fixed
  intro s t pos
  have := (fail s t pos).1
  omega

end Spanning.Euler
