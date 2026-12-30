module

public import Spanning.MarkedChoice
public import Spanning.MarkedCore
public import Spanning.MarkedExtension

@[expose] public section
namespace Spanning

/-- Insert the new marked pair. On a possible exceptional core vertex
prefer the arc from each endpoint when available. The core mark supplies
the paths that the two alternating patterns would otherwise supply. -/
theorem marked_step {n k : Nat} {D : Digraph n} {x y : Fin n} {E : Fin n → Prop}
    (hk : 8 ≤ k) (hn : 2*k+4 ≤ n) (d : Semicomplete D) (h : Strong D (2*k-1))
    (ne : x ≠ y) (single : ∀ i j, E i → E j → i = j) (off : ∀ z, E z → z ≠ x ∧ z ≠ y)
    (ih : ∀ {m : Nat} (f : Fin m → Fin n), m+2 = n →
      (∀ i, f i ≠ x ∧ f i ≠ y) → (∀ i j, f i = f j → i = j) →
      Semicomplete (fun i j => D (f i) (f j)) → Strong (fun i j => D (f i) (f j)) (2*(k-1)-1) →
      ∃ M, Tournament M ∧ Subgraph M (fun i j => D (f i) (f j)) ∧ Strong M (k-1) ∧
        ∀ i, E (f i) → Mark M (k-1) i)
    (hi : n+4 ≤ 3*k) (xy : D x y) (legal : CompatibleOff D x y E) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k ∧ Mark T k x ∧ Mark T k y := by
  classical
  obtain ⟨P,ok,first,second⟩ := marked_choice hk hn hi d h ne single legal
  obtain ⟨U,sub,pairs,asym,core,mark⟩ := marked_core hk hn d h ne single off ih
  let R := fun z => z ≠ x ∧ z ≠ y
  let A := fun z => if E z then D x z else P z
  let B := fun z => if E z then D y z else ¬ P z
  let T : Digraph n := fun a b =>
    (a = x ∧ b = y) ∨ (a = x ∧ R b ∧ A b) ∨ (a = y ∧ R b ∧ B b) ∨
    (R a ∧ ¬ B a ∧ b = y) ∨ (R a ∧ ¬ A a ∧ b = x) ∨ (R a ∧ R b ∧ U a b)
  have gate (z) (rz : R z) :
      (A z → D x z) ∧ (B z → D y z) ∧ (¬ B z → D z y) ∧ (¬ A z → D z x) := by
    by_cases ez : E z
    · have := d.2 z x rz.1
      have := d.2 z y rz.2
      simp only [A,B,ez,ite_true]
      grind
    · have := ok z rz.1 rz.2 ez
      simp only [A,B,ez,ite_false]
      grind
  have keep : Subgraph T D := by
    intro a b e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,r,p⟩|⟨rfl,r,p⟩|⟨r,p,rfl⟩|⟨r,p,rfl⟩|⟨_,_,u⟩
    · exact xy
    · exact (gate _ r).1 p
    · exact (gate _ r).2.1 p
    · exact (gate _ r).2.2.1 p
    · exact (gate _ r).2.2.2 p
    · exact sub _ _ u
  have t : Tournament T := by
    refine ⟨⟨fun a e => d.1 a (keep _ _ e),?_⟩,?_⟩
    · intro a b ab
      have := pairs a b
      unfold T R
      grind
    · intro a b
      have := asym a b
      unfold T R
      grind
  have preserve {i j} (ri : R i) (rj : R j) (e : U i j) : T i j :=
    .inr (.inr (.inr (.inr (.inr ⟨ri,rj,e⟩))))
  have path (z) (zx : z ≠ x) (zy : z ≠ y) (ez : ¬ E z) :
      (P z → T x z ∧ T z y) ∧ (¬ P z → T y z ∧ T z x) := by
    unfold T R A B
    simp only [ez,ite_false]
    grind
  refine ⟨T,t,keep,marked_extension (E := E) (by omega) t (.inl ⟨rfl,rfl⟩) ne ?_ ?_ ?_ ?_ ?_⟩
  · intro r nr sz C a b ha hb ca cb
    obtain ⟨i,j,hi,hj,ci,cj,e⟩ := core r nr sz C a b ha hb ca cb
    refine ⟨i,j,hi,hj,ci,cj,?_⟩
    simp only [List.mem_cons,not_or] at hi hj
    exact preserve ⟨hi.1,hi.2.1⟩ ⟨hj.1,hj.2.1⟩ e
  · intro z zx zy ez
    exact (Classical.em (P z)).imp (path z zx zy ez).1 (path z zx zy ez).2
  · intro r sz
    obtain ⟨z,zx,zy,out,ez,p⟩ := first r sz
    exact ⟨z,zx,zy,out,(path z zx zy ez).1 p⟩
  · intro r sz
    obtain ⟨z,zx,zy,out,ez,p⟩ := second r sz
    exact ⟨z,zx,zy,out,(path z zx zy ez).2 p⟩
  · intro z ez r sz
    obtain ⟨⟨i,ix,iy,ir,ei,iz⟩,⟨j,jx,jy,jr,ej,zj⟩⟩ := mark z ez r sz
    exact ⟨⟨i,ix,iy,ir,ei,preserve ⟨ix,iy⟩ (off z ez) iz⟩,
      ⟨j,jx,jy,jr,ej,preserve (off z ez) ⟨jx,jy⟩ zj⟩⟩

end Spanning
