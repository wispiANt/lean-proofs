module

public import Spanning.UniformArithmetic
public import Spanning.UniformZ
public import Spanning.UniformCharge
public import Spanning.UniformRepair

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D T : Digraph n} {X Y : List (Fin n)}

/-- For a uniform side of order three or five, flexible closure forces
either a cost-neutral flip or a flexible directed triangle. -/
theorem uniform_move (hk : 11 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (size : X.length = 3 ∨ X.length = 5)
    (uniform : ∀ z, z ∉ X → z ∉ Y → ∀ x ∈ X, T z x)
    (low : ∀ x ∈ X, indeg T x = k + (X.length-3)/2) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ (indeg T y = indeg T x + 1 ∨
      ∃ z, z ∉ X ∧ z ∉ Y ∧ Flex T D y z ∧ D x z) := by
  apply Classical.byContradiction
  intro fail
  let K := k + (X.length-3)/2 + 1
  let reach := fun i => ∃ x ∈ X, Reach (Flex T D) [] x i
  let active := fun i => ∃ x ∈ X, D x i
  let zone := fun i => reach i ∧ i ∉ X ∧ i ∉ Y
  let Z := (List.finRange n).filter fun i => decide (zone i ∧ active i)
  let W := (List.finRange n).filter fun i => decide (zone i ∧ ¬ active i)
  let U := Y.filter fun i => decide (reach i)
  let R := X ++ Z ++ W ++ U
  have mz (i) : i ∈ Z ↔ zone i ∧ active i := by simp [Z,List.mem_finRange]
  have mw (i) : i ∈ W ↔ zone i ∧ ¬ active i := by simp [W,List.mem_finRange]
  have mu (i) : i ∈ U ↔ i ∈ Y ∧ reach i := by simp [U]
  have nz : Z.Nodup := (List.nodup_finRange n).filter _
  have nw : W.Nodup := (List.nodup_finRange n).filter _
  have nu : U.Nodup := b.ny.filter _
  have xy := b.disjoint m.1
  have xz : (X ++ Z).Nodup :=
    List.nodup_append.mpr ⟨b.nx,nz,fun _ hx j hz e => ((mz j).mp hz).1.2.1 (e ▸ hx)⟩
  have xzw : (X ++ Z ++ W).Nodup := by
    refine List.nodup_append.mpr ⟨xz,nw,?_⟩
    intro i hi j hj eq
    subst j
    exact (List.mem_append.mp hi).elim ((mw i).mp hj).1.2.1
      (fun p => ((mw i).mp hj).2 ((mz i).mp p).2)
  have nr : R.Nodup := by
    refine List.nodup_append.mpr ⟨xzw,nu,?_⟩
    intro i hi j hj eq
    subst j
    have iy := ((mu i).mp hj).1
    rcases List.mem_append.mp hi with e|iw
    · exact (List.mem_append.mp e).elim (fun ix => xy i ix iy)
        (fun iz => ((mz i).mp iz).1.2.2 iy)
    exact ((mw i).mp iw).1.2.2 iy
  have part (i) : i ∈ R ↔ ((i ∈ X ∨ i ∈ Z) ∨ i ∈ W) ∨ i ∈ U := by
    simp only [R,List.mem_append]
  have xr : X ⊆ R := fun i h => (part i).mpr (.inl (.inl (.inl h)))
  have zr : Z ⊆ R := fun i h => (part i).mpr (.inl (.inl (.inr h)))
  have wr : W ⊆ R := fun i h => (part i).mpr (.inl (.inr h))
  have ur : U ⊆ R := fun i h => (part i).mpr (.inr h)
  have mr (i) : i ∈ R ↔ reach i := by
    constructor
    · intro hi
      rcases (part i).mp hi with ((ix|iz)|iw)|iu
      · exact ⟨i,ix,.refl (by simp)⟩
      · exact ((mz i).mp iz).1.1
      · exact ((mw i).mp iw).1.1
      exact ((mu i).mp iu).2
    intro p
    by_cases ix : i ∈ X
    · exact xr ix
    by_cases iy : i ∈ Y
    · exact ur ((mu i).mpr ⟨iy,p⟩)
    by_cases act : active i
    · exact zr ((mz i).mpr ⟨⟨p,ix,iy⟩,act⟩)
    exact wr ((mw i).mpr ⟨⟨p,ix,iy⟩,act⟩)
  have closed (i) (hi : i ∈ R) (j) (e : Flex T D i j) : j ∈ R := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    exact (mr j).mpr ⟨x,hx,.step p e (by simp)⟩
  have cap (i) (hi : i ∈ R) : indeg T i ≤ K := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    have := reachable_bound m p
    rwa [low x hx] at this
  have big : k ≤ Y.length := by have := b.size; omega
  obtain ⟨F,nf,len,heads⟩ := available m.1 h b b.nx (fun _ v => v) b.lx
  have many : k ≤ F.length := by omega
  have fu : F ⊆ U := by
    intro i fi
    obtain ⟨iy,x,hx,e⟩ := heads i fi
    exact (mu i).mpr ⟨iy,(mr i).mp (closed x (xr hx) i ⟨b.cross x hx i iy,e⟩)⟩
  have fl (i) (fi : i ∈ F) : indeg T i < K := by
    obtain ⟨iy,x,hx,e⟩ := heads i fi
    have neq : indeg T i ≠ indeg T x + 1 := fun eq => fail ⟨x,hx,i,iy,e,.inl eq⟩
    rw [low x hx] at neq
    exact Nat.lt_of_le_of_ne (cap i (ur (fu fi))) neq
  have xf : (X ++ F).Nodup := List.nodup_append.mpr
    ⟨b.nx,nf,fun i ix j fj eq => xy j (eq ▸ ix) (heads j fj).1⟩
  have incl : X ++ F ⊆ R := fun _ hi =>
    (List.mem_append.mp hi).elim (fun ix => xr ix) (fun fi => ur (fu fi))
  have lows (i) (hi : i ∈ X ++ F) : indeg T i < K := by
    rcases List.mem_append.mp hi with ix|fi
    · rw [low i ix]
      exact Nat.lt_succ_self _
    exact fl i fi
  have cases : (X.length = 3 ∧ K = k+1) ∨ (X.length = 5 ∧ K = k+2) := by
    unfold K
    omega
  obtain ⟨lower,upper⟩ := uniform_range hk hn d h m.1 nr xf incl
    (by rw [List.length_append]; omega) closed cap lows (by omega)
  have xrow := uniform_x (Z := Z) (W := W) m.1 b nr (by
    intro i hi
    rcases (part i).mp hi with ((ix|iz)|iw)|iu
    · exact .inl ix
    · exact .inr (.inr (.inl iz))
    · exact .inr (.inr (.inr iw))
    exact .inr (.inl ((mu i).mp iu).1))
  have zrow := uniform_z hk m.1 m.2.1 h b big nr nz xr zr
    (U := U) (fun i => by rw [mr,mu,and_comm]) closed
    (fun i iz => ((mz i).mp iz).1.2)
    (fun i iz => uniform i ((mz i).mp iz).1.2.1 ((mz i).mp iz).1.2.2)
    (fun i iz => ((mz i).mp iz).2) (by
      intro i iz x hx dx y hy e flex
      obtain ⟨_,ix,iy⟩ := ((mz i).mp iz).1
      exact fail ⟨x,hx,y,hy,e,.inr ⟨i,ix,iy,flex,dx⟩⟩)
  have wrow := uniform_w (by omega) d h m.1 nr b.nx xr closed cap wr (by
    intro i iw x ix
    obtain ⟨⟨_,nx,ny⟩,inactive⟩ := (mw i).mp iw
    exact ⟨m.2.1 i x (uniform i nx ny x ix),fun e => inactive ⟨x,ix,e⟩⟩)
  have yrow := uniform_y (by omega) d h m.1 nr nz zr closed cap ur nf fu many fl
  apply uniform_arithmetic hk cases lower upper _ xrow zrow wrow yrow
  · have total := internal_count m.1 nr
    simpa only [R,List.map_append,List.sum_append] using total
  · simp only [R,List.length_append]

end Spanning
