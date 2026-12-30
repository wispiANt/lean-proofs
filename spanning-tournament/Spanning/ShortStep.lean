module

public import Spanning.ShortChoice
public import Spanning.ShortExtension
public import Spanning.PairCore

@[expose] public section
namespace Spanning.Short
open Classical

private theorem short_core {n k : Nat} {D : Digraph n} {x y : Fin n} {N : Fin n → Nat}
    (hk : 15 ≤ k) (hn : 2*k+7 ≤ n ∧ n+6 ≤ 3*k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (ne : x ≠ y)
    (ih : ∀ {m : Nat} (f : Fin m → Fin n), m+2 = n →
      (∀ i, f i ≠ x ∧ f i ≠ y) → (∀ i j, f i = f j → i = j) →
      Semicomplete (fun i j => D (f i) (f j)) → Strong (fun i j => D (f i) (f j)) (2*(k-1)-1) →
      ∃ T, Tournament T ∧ Subgraph T (fun i j => D (f i) (f j)) ∧ Strong T (k-1) ∧
        ∀ i, Mark T (k-1+N (f i)-1) i) :
    ∃ U : Digraph n, Subgraph U D ∧
      (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → a ≠ b → U a b ∨ U b a) ∧
      (∀ a b, U a b → ¬ U b a) ∧
      (∀ r : List (Fin n), r.Nodup → r.length < k-1 → Crosses U (x :: y :: r)) ∧
      ∀ z, z ≠ x → z ≠ y → ∀ r : List (Fin n),
        r.length ≤ (k-1+N z-1) →
        (∃ i, i ≠ x ∧ i ≠ y ∧ i ∉ r ∧ U i z) ∧
        (∃ j, j ≠ x ∧ j ≠ y ∧ j ∉ r ∧ U z j) := by
  obtain ⟨m,f,g,size,avoid,gf,fg⟩ := core_labels (by omega) ne
  have inj (i j) (eq : f i = f j) : i = j := by rw [← gf i,eq,gf]
  have hd : Semicomplete (fun i j => D (f i) (f j)) :=
    ⟨fun _ => d.1 _,fun i j ne' => d.2 _ _ (fun e => ne' (inj i j e))⟩
  have strong := core_strong (k := k-1) (D := D) (by omega)
    (by rwa [show 2*(k-1)+1 = 2*k-1 by omega]) f g (by omega) avoid gf fg
  obtain ⟨V,t,sub,str,mark⟩ := ih f size avoid inj hd strong
  obtain ⟨sd,pairs,asym,cuts⟩ := lift_core (D := D) f g avoid gf fg t sub str
  refine ⟨_,sd,pairs,asym,cuts,?_⟩
  intro z zx zy r len
  have gz := fg z zx zy
  obtain ⟨⟨i,hi,iz⟩,⟨j,hj,zj⟩⟩ := mark (g z) (r.map g) (by simpa only [List.length_map,gz] using len)
  have live (u) (hu : u ∉ r.map g) : f u ∉ r :=
    fun e => hu (List.mem_map.mpr ⟨f u,e,gf u⟩)
  exact ⟨⟨f i,(avoid i).1,(avoid i).2,live i hi,
    by simp only [gf],gz,by rwa [gf]⟩,
    ⟨f j,(avoid j).1,(avoid j).2,live j hj,gz,
    by simp only [gf],by rwa [gf]⟩⟩

/-- Insert a pair and preserve all specified marks. Ordinary core vertices
gain both kinds of neighbor from the pair. Each marked exception already
has the stronger degree guarantee in the core. -/
theorem short_step {n k c e : Nat} {D : Digraph n} {x y : Fin n} {E : Fin n → Prop} {M N : Fin n → Nat}
    (hk : 15 ≤ k) (hn : 2*k+7 ≤ n ∧ n+6 ≤ 3*k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (ne : x ≠ y) (small : ∃ L W : List (Fin n), L.length ≤ 4 ∧ W.length ≤ 2 ∧
      (L.length = 4 → W.length = 0) ∧ (∀ i, E i → i ∈ L) ∧ (∀ i, E i → N i < 2 → i ∈ W))
    (sizeE : ∃ L : List (Fin n), L.length ≤ c ∧ ∀ i, E i → i ∈ L)
    (room : 2*k+2*e+c+5 ≤ n) (high : n+e+c+4 ≤ 3*k)
    (inc : ∀ i, E i → M i+1 ≤ N i) (keepM : ∀ i, M i ≤ N i)
    (off : ∀ z, E z → z ≠ x ∧ z ≠ y)
    (ih : ∀ {m : Nat} (f : Fin m → Fin n), m+2 = n →
      (∀ i, f i ≠ x ∧ f i ≠ y) → (∀ i j, f i = f j → i = j) →
      Semicomplete (fun i j => D (f i) (f j)) → Strong (fun i j => D (f i) (f j)) (2*(k-1)-1) →
      ∃ T, Tournament T ∧ Subgraph T (fun i j => D (f i) (f j)) ∧ Strong T (k-1) ∧
        ∀ i, Mark T (k-1+N (f i)-1) i)
    (bound : ∀ i, M i ≤ e+2) (xy : D x y) (legal : CompatibleOff D x y E) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k ∧ ∀ z, Mark T (k+M z-1) z := by
  obtain ⟨P,ok,first,second⟩ := short_choice (k := k) (by omega) room high
    d h ne sizeE legal
  obtain ⟨U,sub,pairs,asym,core,mark⟩ := short_core (N := N) hk hn d h ne ih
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
  have pat : CompatibleOff T x y E := by
    intro z zx zy ez
    exact (Classical.em (P z)).imp (path z zx zy ez).1 (path z zx zy ez).2
  have attach (z) (zx : z ≠ x) (zy : z ≠ y) (r : List (Fin n))
      (len : r.length ≤ (k-1+N z-1)) :
      (∃ i, i ∉ r ∧ T i z) ∧ (∃ j, j ∉ r ∧ T z j) := by
    obtain ⟨⟨i,ix,iy,ir,iz⟩,⟨j,jx,jy,jr,zj⟩⟩ := mark z zx zy r len
    exact ⟨⟨i,ir,preserve ⟨ix,iy⟩ ⟨zx,zy⟩ iz⟩,⟨j,jr,preserve ⟨zx,zy⟩ ⟨jx,jy⟩ zj⟩⟩
  have ext : Strong T k ∧ Mark T k x ∧ Mark T k y := by
    refine short_extension (E := E) (N := N) (by omega) t (.inl ⟨rfl,rfl⟩) ne ?_ pat ?_ ?_ small (fun i hi => Nat.le_trans (by omega) (inc i hi)) ?_
    · intro r nr sz C a b ha hb ca cb
      obtain ⟨i,j,hi,hj,ci,cj,e⟩ := core r nr sz C a b ha hb ca cb
      refine ⟨i,j,hi,hj,ci,cj,?_⟩
      simp only [List.mem_cons,not_or] at hi hj
      exact preserve ⟨hi.1,hi.2.1⟩ ⟨hj.1,hj.2.1⟩ e
    · intro r sz
      obtain ⟨z,zx,zy,out,ez,p⟩ := first r (by omega)
      exact ⟨z,zx,zy,out,(path z zx zy ez).1 p⟩
    · intro r sz
      obtain ⟨z,zx,zy,out,ez,p⟩ := second r (by omega)
      exact ⟨z,zx,zy,out,(path z zx zy ez).2 p⟩
    · intro z ez r sz
      obtain ⟨zx,zy⟩ := off z ez
      obtain ⟨⟨i,ix,iy,ir,iz⟩,⟨j,jx,jy,jr,zj⟩⟩ :=
        mark z zx zy r sz
      exact ⟨⟨i,ix,iy,ir,preserve ⟨ix,iy⟩ ⟨zx,zy⟩ iz⟩,
        ⟨j,jx,jy,jr,preserve ⟨zx,zy⟩ ⟨jx,jy⟩ zj⟩⟩
  refine ⟨T,t,keep,ext.1,?_⟩
  intro z r hr
  have bz := bound z
  have via (v) (hv : v ∈ r) (pair : v = x ∨ v = y) : ∃ i, i ∉ r ∧ T x i ∧ T i y := by
    obtain ⟨i,ix,iy,alive,ei,pi⟩ := first (r.erase v) (by rw [List.length_erase_of_mem hv]; omega)
    have ne : i ≠ v := by grind
    exact ⟨i,fun e => alive ((List.mem_erase_of_ne ne).mpr e),(path i ix iy ei).1 pi⟩
  have other : ∃ i, i ∉ r ∧ T y i ∧ T i x := by
    obtain ⟨i,ix,iy,alive,ei,pi⟩ := second r (by omega)
    exact ⟨i,alive,(path i ix iy ei).2 pi⟩
  obtain ⟨i,alive,yi,ix⟩ := other
  by_cases zx : z = x
  · subst z
    refine ⟨⟨i,alive,ix⟩,?_⟩
    by_cases hy : y ∈ r
    · obtain ⟨j,live,xj,_⟩ := via y hy (.inr rfl)
      exact ⟨j,live,xj⟩
    exact ⟨y,hy,.inl ⟨rfl,rfl⟩⟩
  by_cases zy : z = y
  · subst z
    refine ⟨?_,i,alive,yi⟩
    by_cases hx : x ∈ r
    · obtain ⟨j,live,_,jy⟩ := via x hx (.inl rfl)
      exact ⟨j,live,jy⟩
    exact ⟨x,hx,.inl ⟨rfl,rfl⟩⟩
  by_cases ez : E z
  · exact attach z zx zy r (by have := inc z ez; omega)
  have lost (v) (hv : v ∈ r) (endpt : v = x ∨ v = y) :
      (∃ i, i ∉ r ∧ T i z) ∧ (∃ j, j ∉ r ∧ T z j) := by
    have short : (r.erase v).length ≤ (k-1+N z-1) := by
      rw [List.length_erase_of_mem hv]
      have := keepM z
      omega
    obtain ⟨⟨i,ix,iy,ir,iz⟩,⟨j,jx,jy,jr,zj⟩⟩ := mark z zx zy _ short
    have ni : i ≠ v := by grind
    have nj : j ≠ v := by grind
    exact ⟨⟨i,fun h => ir ((List.mem_erase_of_ne ni).mpr h),preserve ⟨ix,iy⟩ ⟨zx,zy⟩ iz⟩,
      ⟨j,fun h => jr ((List.mem_erase_of_ne nj).mpr h),preserve ⟨zx,zy⟩ ⟨jx,jy⟩ zj⟩⟩
  by_cases hx : x ∈ r
  · exact lost x hx (.inl rfl)
  by_cases hy : y ∈ r
  · exact lost y hy (.inr rfl)
  rcases pat z zx zy ez with ⟨xz,zy'⟩|⟨yz,zx'⟩
  · exact ⟨⟨x,hx,xz⟩,⟨y,hy,zy'⟩⟩
  exact ⟨⟨y,hy,yz⟩,⟨x,hx,zx'⟩⟩

end Spanning.Short
