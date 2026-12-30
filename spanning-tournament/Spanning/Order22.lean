module

public import Spanning.Order22Flip
public import Spanning.SafeFlip

@[expose] public section
namespace Spanning
namespace Order22
open Classical
variable {n : Nat} {T D : Digraph n} {X Y H : List (Fin n)}

/-- If the heads exhaust their internal score allowance, every one
beats the rest of Y. Moving them across violates the current floor. -/
private theorem head_gain {g : Nat} (t : Tournament T) (b : Bad 9 T X Y)
    (floor : Floor 9 X.length T) (nd : H.Nodup) (sub : H ⊆ Y) (size : 2*g+1 ≤ H.length)
    (tight : H.length = 2*g+1 → H.length < Y.length ∧ Y.length < X.length + H.length) :
    ∃ y ∈ H, g < entries T Y y := by
  apply Classical.byContradiction
  intro no
  have cap (y) (hy : y ∈ H) : entries T Y y ≤ g :=
    Nat.le_of_not_lt fun e => no ⟨y,hy,e⟩
  obtain ⟨ub,sat⟩ := score_limit t nd (g := g)
    (fun y hy => Nat.le_trans (entries_le T nd sub y) (cap y hy))
  have eq := Nat.le_antisymm ub size
  obtain ⟨proper,short⟩ := tight eq
  obtain ⟨A,B,na,nb,len,ma,mb⟩ := split_vertices Y (· ∈ H) b.ny
  have same : A.length = H.length := by
    apply Nat.le_antisymm
    · exact na.length_le_of_subset (fun i hi => ((ma i).mp hi).2)
    · exact nd.length_le_of_subset (fun i hi => (ma i).mpr ⟨sub hi,hi⟩)
  have all : (X ++ H).Nodup := by
    refine List.nodup_append.mpr ⟨b.nx,nd,?_⟩
    intro i hi j hj e
    exact b.disjoint t i hi (e.symm ▸ sub hj)
  have new : Bad 9 T (X ++ H) B := by
    refine ⟨all,nb,by rw [List.length_append]; omega,by omega,?_,?_⟩
    · rw [List.length_append]
      have := b.size
      omega
    intro i hi j hj
    obtain ⟨jy,jh⟩ := (mb j).mp hj
    rcases List.mem_append.mp hi with ix|ih
    · exact b.cross i ix j jy
    have ne : i ≠ j := fun e => jh (e ▸ ih)
    apply (t.1.2 i j ne).resolve_right
    intro e
    have inc : j :: H ⊆ Y := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact jy
      · exact sub h
    have le := entries_le T (List.nodup_cons.mpr ⟨jh,nd⟩) inc i
    have gain : entries T (j :: H) i = entries T H i + 1 := by simp [entries,e]
    have := sat eq i ih
    have := cap i ih
    omega
  have := (floor _ _ new).2
  omega

private theorem repair (order : n = 22) (h : Strong D 17) (t : Tournament T)
    (sub : Subgraph T D) (b : Bad 9 T X Y) (floor : Floor 9 X.length T) (big : 6 ≤ X.length) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad 9 V X Y ∧
      ∀ P Q, Bad 9 V P Q → min P.length Q.length ≤ X.length → Bad 9 T P Q := by
  have size := b.size
  have sides := (floor _ _ b).2
  let g := 9 - Y.length
  obtain ⟨L,nl,ll,good⟩ := good_tails (g := g) t b floor (by unfold g; omega)
  obtain ⟨H,nh,lh,hit⟩ := available t h b nl (fun i hi => (good i hi).1)
    (by unfold g at ll; omega)
  unfold g at ll good
  let q := if Y.length = 7 then 2 else 3
  have lower : 2*q+1 ≤ H.length := by unfold q; split <;> omega
  have tight : H.length = 2*q+1 → H.length < Y.length ∧ Y.length < X.length + H.length := by
    unfold q
    split <;> omega
  obtain ⟨y,yh,score⟩ := head_gain t b floor nh (fun i hi => (hit i hi).1) lower tight
  obtain ⟨hy,x,xl,e⟩ := hit y yh
  obtain ⟨hx,p⟩ := good x xl
  obtain ⟨tv,sv,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  refine ⟨_,tv,sv,fun c => tv.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),?_⟩
  intro P Q
  apply safe_flip t b floor hx hy
  · omega
  · unfold q at score
    split at score <;> omega
  · unfold q at score
    split at score <;> omega

private theorem finish (order : n = 22) (h : Strong D 17) (t : Tournament T)
    (sub : Subgraph T D) (f : Floor 9 6 T) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V 9 := by
  have step (j : Nat) : ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Floor 9 (6+j) V := by
    induction j with
    | zero => exact ⟨T,t,sub,f⟩
    | succ j ih =>
      obtain ⟨W,tw,sw,fw⟩ := ih
      apply raise_floor tw sw fw
      intro U A B tu su fu b eq
      by_cases ab : A.length ≤ B.length
      · rw [Nat.min_eq_left ab] at eq
        rw [← eq] at fu ⊢
        exact repair order h tu su b fu (by omega)
      rw [Nat.min_eq_right (by omega)] at eq
      rw [← eq] at fu ⊢
      obtain ⟨V,tv,sv,gone,keep⟩ := repair order (rev_strong h) (rev_tournament tu)
        (rev_subgraph su) b.dual fu.dual (by omega)
      exact ⟨rev V,rev_tournament tv,rev_subgraph sv,fun c => gone c.dual,
        fun P Q c small => (keep Q P c.dual (by rwa [Nat.min_comm])).dual⟩
  obtain ⟨V,tv,sv,fv⟩ := step 17
  exact ⟨V,tv,sv,strong_of_floor tv (by omega) (by rw [show n + 1 = 6 + 17 by omega]; exact fv)⟩

end Order22

/-- At order 22, remove five-vertex sides while keeping the two
semidegrees at least ten, then use unrestricted single-arc repairs. -/
theorem bangJensenJordan_order22 {D : Digraph 22} (d : Semicomplete D) (h : Strong D 17) :
    ∃ T : Digraph 22, Tournament T ∧ Subgraph T D ∧ Strong T 9 := by
  obtain ⟨T,t,sub,_,f⟩ := Order22.six_floor rfl d h
  exact Order22.finish rfl h t sub f

end Spanning
