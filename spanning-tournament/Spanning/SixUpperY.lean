module

public import Spanning.NineHit
public import Spanning.UniformRows

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y R A U F H Z : List (Fin n)}

/-- A zero-score vertex in U is unique. If all members of U are required
as heads for the covering inequality, even this exception disappears. -/
theorem upper_cover (hk : 13 ≤ k) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (eq : X.length = 6) (big : 2*k-1 ≤ Y.length) (nr : R.Nodup)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (na : A.Nodup) (nu : U.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) (mu : ∀ i, i ∈ U ↔ i ∈ R ∧ i ∈ Y)
    (la : 0 < A.length) (cap : ∀ i ∈ R, indeg T i ≤ k+2) :
    ∃ H : List (Fin n), H.Nodup ∧ H ⊆ U ∧ (∀ i ∈ H, ∃ j ∈ Y, j ∉ R ∧ T j i) ∧
    k+A.length ≤ H.length+6 ∧
    ∃ e : Nat, e ≤ 1 ∧ k+A.length+e ≤ U.length+6 ∧
      ∀ L : List (Fin n), L.Nodup → L ⊆ U →
        (L.filter fun i => decide (entries T Y i = 0)).length ≤ e := by
  have short : U.length < 2*k-1 := by
    have ub (i) (hi : i ∈ U) : entries T U i ≤ k-4 := by
      have := block_count_row (H := []) m.1 b i ((mu i).mp hi).2 nu b.nx (fun _ e => e)
        (fun j jx ju => b.disjoint m.1 j jx ((mu j).mp ju).2) (by simp)
      have := cap i ((mu i).mp hi).1
      omega
    have := (score_limit m.1 nu ub).1
    omega
  obtain ⟨H,nh,sub,hit,cover⟩ := seven_cover_at h m b nr closed na nu ma mu la big
  have ext (i) (hi : i ∈ H) : ∃ j ∈ Y, j ∉ R ∧ T j i := by
    obtain ⟨j,jy,ju,ji⟩ := hit i hi
    exact ⟨j,jy,fun jr => ju ((mu j).mpr ⟨jr,jy⟩),ji⟩
  let P (i) := decide (entries T Y i = 0)
  have zero (i) (iz : i ∈ U.filter P) (j) (jy : j ∈ Y) (ji : T j i) : False := by
    have nzero : 0 < entries T Y i := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨jy,decide_eq_true ji⟩)
    have yes : entries T Y i = 0 := of_decide_eq_true (List.mem_filter.mp iz).2
    omega
  have nz : (U.filter P).Nodup := nu.filter _
  have one := (score_limit (g := 0) m.1 nz (by
    intro i hi
    have := entries_le T nz (X := Y) (fun j hj => ((mu j).mp (List.mem_filter.mp hj).1).2) i
    have : entries T Y i = 0 := of_decide_eq_true (List.mem_filter.mp hi).2
    omega)).1
  have nd : (H ++ U.filter P).Nodup := by
    refine List.nodup_append.mpr ⟨nh,nz,?_⟩
    intro i hi j hj eq
    subst j
    obtain ⟨j,jy,_,ji⟩ := hit i hi
    exact zero i hj j jy ji
  have cnt := nd.length_le_of_subset (l₂ := U)
    (fun _ hi => (List.mem_append.mp hi).elim (fun e => sub e) (fun e => (List.mem_filter.mp e).1))
  rw [List.length_append] at cnt
  refine ⟨H,nh,sub,ext,by omega,(U.filter P).length,one,by omega,?_⟩
  intro L nl lu
  apply List.Nodup.length_le_of_subset (nl.filter _)
  intro i hi
  exact List.mem_filter.mpr ⟨lu (List.mem_filter.mp hi).1,(List.mem_filter.mp hi).2⟩

theorem upper_y (hk : 13 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (m : Minimum T D) (b : Bad k T X Y) (eq : X.length = 6)
    (nr : R.Nodup) (na : A.Nodup) (_nu : U.Nodup) (nz : Z.Nodup) (zr : Z ⊆ R)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) (mu : ∀ i, i ∈ U ↔ i ∈ R ∧ i ∈ Y)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ k+2)
    (nf : F.Nodup) (fu : F ⊆ U) (low : ∀ i ∈ F, indeg T i < k+2)
    (nh : H.Nodup) (hu : H ⊆ U) (hit : ∀ i ∈ H, ∃ j ∈ Y, j ∉ R ∧ T j i) :
    (U.map (entries T R)).sum + (6-A.length)*U.length + H.length + F.length ≤ (k+2)*U.length ∧
    (U.map (entries T R)).sum + 2*k*U.length + (Z.map (entries (Forced D) U)).sum +
      F.length ≤ (k+2+R.length)*U.length := by
  obtain ⟨I,L,ni,nl,part,mi,ml⟩ := split_vertices X (· ∈ R) b.nx
  have len : L.length = 6 - A.length := by
    have := na.length_le_of_subset (l₂ := I) fun i h => (mi _).mpr ((ma i).mp h).symm
    have := ni.length_le_of_subset (l₂ := A) fun i h => (ma _).mpr ((mi i).mp h).symm
    omega
  rw [entries_swap (Forced D)]
  let p := fun i => decide (i ∈ F)
  let q := fun i => decide (i ∈ H)
  have sum (S : List (Fin n)) (sub : S ⊆ U) :
      (S.map (entries T R)).sum + L.length*S.length + (S.filter q).length +
        (S.filter p).length ≤ (k+2)*S.length ∧
      (S.map (entries T R)).sum + 2*k*S.length + (S.map (entries (rev (Forced D)) Z)).sum +
        (S.filter p).length ≤ (k+2+R.length)*S.length := by
    induction S with
    | nil => simp
    | cons i S ih =>
      obtain ⟨ir,iy⟩ := (mu i).mp (sub (List.mem_cons_self ..))
      have cr := block_count_row m.1 b i iy nr nl (fun j hj => ((ml j).mp hj).1)
        (fun j hj => ((ml j).mp hj).2) (hit i)
      have rr := (retained_row (by omega) d h m.1 nr nz zr closed i ir).1
      have recs := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      have := cap i ir
      have lowi := low i
      by_cases fi : i ∈ F <;> by_cases hi : i ∈ H <;>
        simp [p,q,fi,hi,Nat.mul_succ] at cr recs lowi ⊢ <;> omega
  have lf : F.length ≤ (U.filter p).length := nf.length_le_of_subset
    (fun _ hi => List.mem_filter.mpr ⟨fu hi,decide_eq_true hi⟩)
  have lh : H.length ≤ (U.filter q).length := nh.length_le_of_subset
    (fun _ hi => List.mem_filter.mpr ⟨hu hi,decide_eq_true hi⟩)
  have := sum U (fun _ e => e)
  rw [len] at this
  omega

end Spanning
