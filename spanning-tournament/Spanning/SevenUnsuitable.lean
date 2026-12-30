module

public import Spanning.SevenSide
public import Spanning.UniformRows

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k e : Nat} {T : Digraph n} {X Y S P B I : List (Fin n)}

/-- Incoming arcs from disjoint sets count separately toward the indegree. -/
private theorem incoming (T : Digraph n) (b : Bad k T X Y) (t : Tournament T)
    (ni : I.Nodup) (out : ∀ i ∈ I, i ∉ X ∧ i ∉ Y)
    (np : P.Nodup) (py : P ⊆ Y) (s) :
    entries T X s + entries T I s + entries T P s ≤ indeg T s := by
  have xi : (X ++ I).Nodup := List.nodup_append.mpr
    ⟨b.nx,ni,fun i ix j ji e => (out j ji).1 (e ▸ ix)⟩
  have nd : ((X ++ I) ++ P).Nodup := by
    refine List.nodup_append.mpr ⟨xi,np,?_⟩
    intro i hi j jp eq
    subst j
    exact (List.mem_append.mp hi).elim (fun ix => b.disjoint t i ix (py jp))
      (fun ii => (out i ii).2 (py jp))
  have le := entries_le T nd (X := List.finRange n) (fun i _ => List.mem_finRange i) s
  unfold entries at le ⊢
  rw [indeg_eq_filter]
  rwa [List.filter_append,List.filter_append,List.length_append,List.length_append] at le

/-- A mate loses to all six source vertices other than the excluded tail. -/
private theorem mate_losses (b : Bad k T X Y) (eq : X.length = 7)
    (x) (hx : x ∈ X) (s) (m : Mate k T X Y x s) : 6 ≤ entries T X s := by
  have incl : X.erase x ⊆ X.filter fun i => decide (T i s) := by
    intro i hi
    obtain ⟨ne,ix⟩ := b.nx.mem_erase_iff.mp hi
    exact List.mem_filter.mpr ⟨ix,decide_eq_true (m.2.2.2.1 i ix ne)⟩
  have le := (b.nx.erase _).length_le_of_subset incl
  rw [List.length_erase_of_mem hx,eq] at le
  exact le

private theorem allowance (hk : 15 ≤ k) (t : Tournament T) (b : Bad k T X Y)
    (ni : I.Nodup) (out : ∀ i ∈ I, i ∉ X ∧ i ∉ Y) (short : I.length ≤ k-5)
    (poor : ∀ i ∈ I, indeg T i ≤ k + entries T X i ∨ entries T Y i ≤ 6)
    (np : P.Nodup) (py : P ⊆ Y)
    (extra : e = 0 ∨ (e = 1 ∧ ∃ i ∈ I, indeg T i + 5 ≤ k + entries T X i)) :
    I.length * P.length + I.length * (I.length-1)/2 + 5*e ≤
      (P.map (entries T I)).sum + I.length*k := by
  let save := fun i => decide (indeg T i + 5 ≤ k + entries T X i)
  have row (i) (hi : i ∈ I) :
      entries T I i + entries T P i + (if save i then 5 else 0) ≤ k := by
    have inc := incoming T b t ni out np py i
    by_cases better : indeg T i + 5 ≤ k + entries T X i
    · simp only [save,better,decide_true,ite_true]
      omega
    simp only [save,better,decide_false,Bool.false_eq_true,ite_false]
    rcases poor i hi with good|few
    · omega
    have le := entries_le T np py i
    have nd : (i :: (I.filter fun j => decide (T j i))).Nodup := List.nodup_cons.mpr
      ⟨by simp [t.1.1],ni.filter _⟩
    have bound : entries T I i + 1 ≤ I.length := nd.length_le_of_subset (by
      intro j hj
      exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (fun h => (List.mem_filter.mp h).1))
    omega
  have sum (L : List (Fin n)) (incl : L ⊆ I) :
      (L.map (entries T I)).sum + L.length * P.length + 5*(L.filter save).length ≤
        (L.map (entries (rev T) P)).sum + L.length*k := by
    induction L with
    | nil => simp
    | cons i l ih =>
      have hi := incl (List.mem_cons_self ..)
      have := ih (fun _ e => incl (List.mem_cons_of_mem _ e))
      have pay := row i hi
      have pair : P.length ≤ entries T P i + entries (rev T) P i := by
        unfold entries
        rw [← List.length_append]
        apply np.length_le_of_subset
        intro j hj
        have ne : j ≠ i := fun eq => (out i hi).2 (eq ▸ py hj)
        exact List.mem_append.mpr ((t.1.2 _ _ ne).imp
          (fun e => List.mem_filter.mpr ⟨hj,decide_eq_true e⟩)
          (fun e => List.mem_filter.mpr ⟨hj,decide_eq_true e⟩))
      cases e : save i <;> simp only [e,List.filter_cons,List.length_cons,List.map_cons,
        List.sum_cons,Nat.succ_mul,ite_true,Bool.false_eq_true,ite_false] at pay ⊢ <;> omega
  have profit : e ≤ (I.filter save).length := by
    rcases extra with rfl|⟨rfl,i,hi,good⟩
    · omega
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,decide_eq_true good⟩)
  have total := sum I (fun _ h => h)
  have count := internal_count t ni
  rw [entries_swap T P I,Nat.mul_sub,Nat.mul_one]
  omega

/-- Charge up to k−5 unsuitable separator vertices, both with and
without the low vertices of Z. When the truncation is inactive, an
excluded tail supplies a mate that saves five additional units. -/
theorem unsuitable (hk : 15 ≤ k) (t : Tournament T) (b : Bad k T X Y) (eq : X.length = 7)
    (ns : S.Nodup) (ms : ∀ i, i ∈ S ↔ i ∉ X ∧ i ∉ Y)
    (np : P.Nodup) (py : P ⊆ Y) (nb : B.Nodup) (by' : B ⊆ Y)
    (dis : ∀ i ∈ P, i ∉ B)
    (ex : e = 0 ∨ (e = 1 ∧ ∃ x ∈ X, Excluded k T X Y x)) :
    ∃ I : List (Fin n), I.Nodup ∧ I ⊆ S ∧ I.length ≤ k-5 ∧
      (I.length < k-5 → ∀ s ∈ S, s ∉ I → k + entries T X s < indeg T s ∧ 7 ≤ entries T Y s) ∧
      I.length * P.length + I.length * (I.length-1)/2 + (if I.length < k-5 then 5*e else 0) ≤
        (P.map (entries T I)).sum + I.length*k ∧
      I.length * (P.length+B.length) + I.length * (I.length-1)/2 +
          (if I.length < k-5 then 5*e else 0) ≤
        (P.map (entries T I)).sum + (B.map (entries T S)).sum + I.length*k := by
  let poor := fun i => indeg T i ≤ k + entries T X i ∨ entries T Y i ≤ 6
  let J := S.filter fun i => decide (poor i)
  let I := J.take (k-5)
  have ni : I.Nodup := (ns.filter _).take
  have mem (i) : i ∈ J ↔ i ∈ S ∧ poor i := by simp [J]
  have ij : I ⊆ J := fun _ h => List.mem_of_mem_take h
  have incl : I ⊆ S := fun i h => ((mem i).mp (ij h)).1
  have out (i) (hi : i ∈ I) := (ms i).mp (incl hi)
  have low (i) (hi : i ∈ I) := ((mem i).mp (ij hi)).2
  have len : I.length = min (k-5) J.length := List.length_take
  have short : I.length ≤ k-5 := by omega
  have full (lt : I.length < k-5) : I = J := List.take_of_length_le (by omega)
  have good (lt : I.length < k-5) (s) (hs : s ∈ S) (no : s ∉ I) :
      k + entries T X s < indeg T s ∧ 7 ≤ entries T Y s := by
    rw [full lt] at no
    have bad : ¬ poor s := fun p => no ((mem s).mpr ⟨hs,p⟩)
    unfold poor at bad
    omega
  let gain := if I.length < k-5 then e else 0
  have extra : gain = 0 ∨ (gain = 1 ∧ ∃ i ∈ I, indeg T i + 5 ≤ k + entries T X i) := by
    by_cases lt : I.length < k-5
    · simp only [gain,lt,ite_true]
      rcases ex with zero|⟨one,x,hx,a,_,_,ma,_⟩
      · exact .inl zero
      have := mate_losses b eq x hx a ma
      have := ma.2.2.2.2
      refine .inr ⟨one,a,?_,by omega⟩
      rw [full lt]
      exact (mem a).mpr ⟨(ms a).mpr ⟨ma.1,ma.2.1⟩,.inl (by omega)⟩
    exact .inl (by simp [gain,lt])
  have bonus : (if I.length < k-5 then 5*e else 0) = 5*gain := by unfold gain; split <;> simp
  have both : (P ++ B).Nodup := List.nodup_append.mpr
    ⟨np,nb,fun i hi j hj e => dis i hi (e.symm ▸ hj)⟩
  have sub : P ++ B ⊆ Y := fun _ h => (List.mem_append.mp h).elim (fun v => py v) (fun v => by' v)
  have first := allowance hk t b ni out short low np py extra
  have second := allowance hk t b ni out short low both sub extra
  rw [List.length_append,List.map_append,List.sum_append] at second
  have mono (L : List (Fin n)) : (L.map (entries T I)).sum ≤ (L.map (entries T S)).sum := by
    induction L with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (entries_le T ni incl i) ih
  have := mono B
  refine ⟨I,ni,incl,short,good,?_,?_⟩ <;> rw [bonus] <;> omega

end Spanning.SevenSide
