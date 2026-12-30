module

public import Spanning.SixSideCycle

@[expose] public section
namespace Spanning.SixSide.Cycle
open Classical
variable {n k : Nat} {T W : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

private theorem mixed_count {g : Fin n → Nat} {a : Fin n} {w : Nat} (tw : Tournament W)
    (nd : U.Nodup) (large : 3 ≤ U.length) (small : U.length ≤ 6)
    (au : a ∈ U) (zu : z ∈ U) (az : a ≠ z) (gdef : g = entries (rev W) U)
    (ca : g a + w + 3 ≤ U.length) (cz : g z + 2 ≤ U.length)
    (other : ∀ i ∈ U, i ≠ a → i ≠ z → g i + 3 ≤ U.length)
    (high : (5 ≤ w ∨ (3 ≤ w ∧ g z + 4 ≤ U.length)) ∨
      (U.length ≤ 5 ∧ 1 ≤ w ∧ g z + 3 ≤ U.length)) : False := by
  subst g
  let L := (U.erase z).erase a
  have ae := nd.mem_erase_iff.mpr ⟨az,au⟩
  have ml (i) : i ∈ L ↔ i ≠ a ∧ i ≠ z ∧ i ∈ U := by
    unfold L
    rw [(nd.erase z).mem_erase_iff,nd.mem_erase_iff]
  let A := a :: z :: L
  have na : A.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,(nd.erase _).erase _⟩⟩
    · simp [ml,az]
    simp [ml]
  have sub : A ⊆ U := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|p
    · exact au
    rcases List.mem_cons.mp p with rfl|q
    · exact zu
    exact ((ml i).mp q).2.2
  have len : L.length = U.length-2 := by
    unfold L
    rw [List.length_erase_of_mem ae,List.length_erase_of_mem zu]
    omega
  have le := entries_le (rev W) na sub
  have cnt := internal_count (rev_tournament tw) na
  simp only [A,List.map_cons,List.sum_cons,List.length_cons] at cnt
  change 2*(entries (rev W) A a + (entries (rev W) A z + (L.map (entries (rev W) A)).sum)) + (L.length+1+1) = (L.length+1+1)*(L.length+1+1) at cnt
  have l := (sum_cap L (entries (rev W) A) (U.length-3) (by
    intro i hi
    obtain ⟨ia,iz,iu⟩ := (ml i).mp hi
    have := other i iu ia iz
    have := le i
    omega)).1
  have := le a
  have := le z
  rw [len] at cnt l
  have choices : U.length = 3 ∨ U.length = 4 ∨ U.length = 5 ∨ U.length = 6 := by omega
  rcases choices with e|e|e|e <;> rw [e] at cnt l <;> omega

variable (p : Cycle k T W X Y x y z)
include p

theorem separator (shape : (X.length = 6 ∧ (∀ i ∈ X, k < indeg T i) ∧
    (indeg T z = k+2 ∨ 6 ≤ entries T Y z)) ∨ (X.length = 5 ∧ indeg T z = k+1))
    (c : Bad k W U V) (large : 3 ≤ U.length) (small : U.length ≤ X.length)
    (zu : z ∈ U) (yv : y ∈ V) : False := by
  have xu : x ∉ U := fun e => p.tw.2 _ _ p.yx (c.cross x e y yv)
  have xv : x ∉ V := fun e => p.tw.2 _ _ p.xz (c.cross z zu x e)
  have yu : y ∉ U := fun e => c.disjoint p.tw y e yv
  have old (i) (hi : i ∈ U) (ne : i ≠ z) (j) (hj : j ∈ V) : T i j := by
    rcases p.arcs _ _ (c.cross i hi j hj) with e|e|e|e
    · exact e
    · exact False.elim (yu (e.1 ▸ hi))
    · exact False.elim (xu (e.1 ▸ hi))
    · exact False.elim (ne e.1)
  have size := c.size
  have lx : X.length = 5 ∨ X.length = 6 := by rcases shape with h|h <;> omega
  have noY (i) (iu : i ∈ U) : i ∉ Y := by
    intro iy
    have cap := six_wins_bound p.tw (p.b.nx.erase x) c.ny
      (fun j hj => p.miss c i iu iy xv j (List.mem_of_mem_erase hj)) z (c.cross z zu)
    have wins : (X.erase x).length ≤ entries (rev W) (X.erase x) z := by
      apply List.Nodup.length_le_of_subset (p.b.nx.erase x)
      intro a ha
      obtain ⟨ne,ax⟩ := p.b.nx.mem_erase_iff.mp ha
      have za := p.off z a (p.beats a ax)
        (.inl (fun e => p.zx (e.symm ▸ p.hx))) (.inr ne) (.inl (fun e => p.zy (e.symm ▸ p.hy)))
      exact List.mem_filter.mpr ⟨ha,decide_eq_true za⟩
    rw [List.length_erase_of_mem p.hx] at wins
    rw [p.same] at cap
    have := p.deg z
    omega
  by_cases meet : ∃ a ∈ U, a ∈ X
  case neg =>
    exact p.shrink c large small z zu xv old (fun i hi _ =>
      p.clean i (fun ix => meet ⟨i,hi,ix⟩) (noY i hi))
  obtain ⟨a,au,ax⟩ := meet
  obtain ⟨B,L,nb,nl,len,mb,ml⟩ := split_vertices Y (· ∈ V) p.b.ny
  have by' := (mb y).mpr ⟨p.hy,yv⟩
  have win (i) (hi : i ∈ B.erase y) : T z i := by
    obtain ⟨ne,ib⟩ := nb.mem_erase_iff.mp hi
    rcases p.arcs _ _ (c.cross z zu i ((mb i).mp ib).2) with e|e|e|e
    · exact e
    · exact False.elim (p.zy (e.1.symm ▸ p.hy))
    · exact False.elim (p.zx (e.1.symm ▸ p.hx))
    · exact False.elim (ne e.2)
  have cost : 5 ≤ L.length ∨ (3 ≤ L.length ∧ indeg T z = k+2) ∨ (2 ≤ L.length ∧ X.length = 5 ∧ indeg T z = k+1) := by
    by_cases many : 6 ≤ entries T Y z
    case neg =>
      have nd : (X ++ B.erase y).Nodup := List.nodup_append.mpr
        ⟨p.b.nx,nb.erase _,fun i hi j hj eq => p.b.disjoint p.t i hi
          (eq.symm ▸ ((mb j).mp (List.mem_of_mem_erase hj)).1)⟩
      have cap := six_wins_bound p.t (List.nodup_nil (α := Fin n)) nd (by simp) z
        (fun i hi => (List.mem_append.mp hi).elim (p.beats i) (win i))
      rw [List.length_append,List.length_erase_of_mem by'] at cap
      have := p.b.size
      rcases shape with ⟨_,_,r|r⟩|⟨_,r⟩ <;> omega
    have le : entries T Y z ≤ (y :: L).length := by
      apply List.Nodup.length_le_of_subset (p.b.ny.filter _)
      intro i hi
      obtain ⟨iy,iz⟩ := List.mem_filter.mp hi
      apply List.mem_cons.mpr
      by_cases eq : i = y
      · exact .inl eq
      right
      refine (ml i).mpr ⟨iy,fun iv => ?_⟩
      exact p.t.2 _ _ (win i (nb.mem_erase_iff.mpr ⟨eq,(mb i).mpr ⟨iy,iv⟩⟩))
        (of_decide_eq_true iz)
    rw [List.length_cons] at le
    omega
  let w := if X.length = 6 then L.length else L.length-1
  have ca (i) (iu : i ∈ U) (ix : i ∈ X) :
      entries (rev W) U i + w + 3 ≤ U.length := by
    have nd : (L ++ V).Nodup := List.nodup_append.mpr
      ⟨nl,c.ny,fun j hj l hl e => ((ml j).mp hj).2 (e.symm ▸ hl)⟩
    have cap := six_wins_bound p.tw c.nx nd (fun j hj h =>
      (List.mem_append.mp h).elim (fun jl => noY j hj ((ml j).mp jl).1)
        (c.disjoint p.tw j hj)) i (fun j hj => (List.mem_append.mp hj).elim
      (fun jl => p.xy i ix j ((ml j).mp jl).1 (.inl (fun e => xu (e ▸ iu)))) (c.cross i iu j))
    rw [List.length_append,p.same] at cap
    have := p.deg i
    unfold w
    rcases shape with ⟨_,hi,_⟩|⟨_,_⟩
    · have := hi i ix
      split <;> omega
    split <;> omega
  have cz := six_wins_bound p.tw c.nx c.ny (c.disjoint p.tw) z (c.cross z zu)
  rw [p.same] at cz
  have := p.deg z
  have ww : 1 ≤ w := by unfold w; split <;> omega
  apply mixed_count (w := w) p.tw c.nx large (by omega) au zu (fun e => p.zx (e ▸ ax))
    rfl (ca a au ax) (by omega) _ (by
      unfold w
      rcases shape with ⟨_,_,r|r⟩|⟨_,r⟩ <;> split <;> omega)
  intro i iu _ ne
  by_cases ix : i ∈ X
  · have := ca i iu ix
    omega
  have ix' := p.off i x (p.clean i ix (noY i iu))
    (.inl (fun e => xu (e ▸ iu))) (.inl ne) (.inl (fun e => yu (e ▸ iu)))
  have cap := six_wins_bound p.tw c.nx (List.nodup_cons.mpr ⟨xv,c.ny⟩) (by
    intro j hj h
    exact (List.mem_cons.mp h).elim (fun e => xu (e ▸ hj)) (c.disjoint p.tw j hj)) i
    (fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ ix') (c.cross i iu j))
  rw [List.length_cons,p.same] at cap
  have := p.deg i
  omega

end Spanning.SixSide.Cycle
