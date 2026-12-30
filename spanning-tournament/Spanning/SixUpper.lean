module

public import Spanning.SixUpperX
public import Spanning.SixUpperY
public import Spanning.SixUpperC
public import Spanning.SixUpperZ
public import Spanning.SixUpperArithmetic

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y : List (Fin n)}

/-- In the upper six-vertex case, flexible closure forces a flip or a
triangle reversal with enough incoming arcs for the crossing argument. -/
theorem six_upper_move (hk : 13 ≤ k) (hi : k ≤ 17) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (eq : X.length = 6) (deg : ∀ i ∈ X, k < indeg T i) :
    ∃ x ∈ X, indeg T x = k+1 ∧ ∃ y ∈ Y, D y x ∧ 1 ≤ entries T Y y ∧
      (indeg T y = k+2 ∨ (entries (rev T) X x = 3 ∧
        (∀ j, j ∉ X → j ∉ Y → T j x) ∧ ∃ z, z ∉ X ∧ z ∉ Y ∧
          (∀ i ∈ X, T z i) ∧ Flex T D y z ∧ D x z ∧ (indeg T z = k+2 ∨ 6 ≤ entries T Y z))) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨order,big⟩ := six_side_order hk hn d h m b eq
  obtain ⟨_,G,ng,gx,lg,good⟩ := six_side_structure m.1 b eq deg
  let L := X.filter fun i => decide (indeg T i = k+1)
  have nl : L.Nodup := b.nx.filter _
  have ml (i) : i ∈ L ↔ i ∈ X ∧ indeg T i = k+1 := by simp [L]
  have lx : L ⊆ X := fun i hi => ((ml i).mp hi).1
  have gl : G ⊆ L := fun i gi => (ml i).mpr ⟨gx gi,(good i gi).1⟩
  have := ng.length_le_of_subset gl
  let R := (List.finRange n).filter fun i => decide (∃ x ∈ L, Reach (Flex T D) [] x i)
  have nr : R.Nodup := (List.nodup_finRange n).filter _
  have mr (i) : i ∈ R ↔ ∃ x ∈ L, Reach (Flex T D) [] x i := by simp [R,List.mem_finRange]
  have lr : L ⊆ R := fun x hx => (mr x).mpr ⟨x,hx,.refl (by simp)⟩
  have gr : G ⊆ R := fun _ hi => lr (gl hi)
  have closed (i) (ir : i ∈ R) (j) (ij : Flex T D i j) : j ∈ R := by
    obtain ⟨x,hx,p⟩ := (mr i).mp ir
    exact (mr j).mpr ⟨x,hx,.step p ij (by simp)⟩
  have cap (i) (ir : i ∈ R) : indeg T i ≤ k+2 := by
    obtain ⟨x,hx,p⟩ := (mr i).mp ir
    have := reachable_bound m p
    rw [((ml x).mp hx).2] at this
    exact this
  have hr := upper_order m.1 nr cap (by
    obtain ⟨x,xl⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
    exact ⟨x,lr xl,by rw [((ml x).mp xl).2]; omega⟩)
  obtain ⟨A,S,na,ns,las,ma,ms,sa⟩ := split_closure_sum (entries T R) R (· ∈ X) nr
  obtain ⟨U,C,nu,nc,luc,mu',mc',su⟩ := split_closure_sum (entries T R) S (· ∈ Y) ns
  have mu (i) : i ∈ U ↔ i ∈ R ∧ i ∈ Y := by
    rw [mu',ms]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun ix => b.disjoint m.1 i ix e.2⟩,e.2⟩⟩
  have mc (i) : i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y := by rw [mc',ms,and_assoc]
  have cr : C ⊆ R := fun i ic => ((mc i).mp ic).1
  have la : L.length ≤ A.length :=
    nl.length_le_of_subset (fun x hx => (ma x).mpr ⟨lr hx,lx hx⟩)
  have ax := na.length_le_of_subset (l₂ := X) (fun i ia => ((ma i).mp ia).2)
  have cx := closure_outside_length m.1 b nc (fun i ic => ((mc i).mp ic).2)
  obtain ⟨V,J,nv,nj,lvj,mv,mj,sv⟩ := split_closure_sum (entries T R) C
    (fun i => ∃ x ∈ X, T x i) nc
  obtain ⟨Z,W,nz,nw,lzw,mz,mw,sz⟩ := split_closure_sum (entries T R) J
    (fun i => ∃ x ∈ G, D x i) nj
  have vc : V ⊆ C := fun i iv => ((mv i).mp iv).1
  have jc : J ⊆ C := fun i ij => ((mj i).mp ij).1
  have zj : Z ⊆ J := fun i iz => ((mz i).mp iz).1
  have zr : Z ⊆ R := fun _ iz => cr (jc (zj iz))
  have wr : W ⊆ R := fun i iw => cr (jc ((mw i).mp iw).1)
  have beats (i) (ij : i ∈ J) (x) (xx : x ∈ X) : T i x :=
    (m.1.1.2 i x (fun e => ((mc i).mp (jc ij)).2.1 (e.symm ▸ xx))).resolve_right
      fun xi => ((mj i).mp ij).2 ⟨x,xx,xi⟩
  obtain ⟨lv,costA⟩ := upper_source m.1 b eq deg nr na nc ma mc nl ml lr nv vc
    (fun i iv => ((mv i).mp iv).2)
  obtain ⟨H,nh,hu,hit,lh,e,he,le,exc⟩ := upper_cover hk h m b eq big nr closed na nu ma mu
    (by omega) cap
  obtain ⟨M,nm,lm,heads⟩ := available m.1 h b nl lx (by omega)
  have mx : M ⊆ U := by
    intro i im
    obtain ⟨iy,x,xl,arc⟩ := heads i im
    exact (mu i).mpr ⟨closed x (lr xl) i ⟨b.cross x (lx xl) i iy,arc⟩,iy⟩
  let q := fun i => decide (entries T Y i = 0)
  let F := M.filter fun i => !q i
  have nf : F.Nodup := nm.filter _
  have fu : F ⊆ U := fun _ fi => mx (List.mem_filter.mp fi).1
  have large : k+V.length-3-e ≤ F.length := by
    have := (List.filter_append_perm q M).length_eq
    change (M.filter q ++ F).length = M.length at this
    rw [List.length_append] at this
    have := nl.length_le_of_subset lx
    have cut : (M.filter q).length ≤ e := exc M nm mx
    omega
  have low (i) (fi : i ∈ F) : indeg T i < k+2 := by
    obtain ⟨im,nzero⟩ := List.mem_filter.mp fi
    obtain ⟨iy,x,xl,arc⟩ := heads i im
    simp [q] at nzero
    exact Nat.lt_of_le_of_ne (cap i ((mu i).mp (fu fi)).1)
      fun d => fail ⟨x,lx xl,((ml x).mp xl).2,i,iy,arc,by omega,.inl d⟩
  obtain ⟨costU,chargeU⟩ := upper_y hk d h m b eq nr na nu nz zr ma mu closed cap nf fu low nh hu hit
  have costW := uniform_w (by omega) d h m.1 nr ng gr closed cap wr (by
    intro i iw x xg
    obtain ⟨ij,no⟩ := (mw i).mp iw
    exact ⟨m.2.1 i x (beats i ij x (gx xg)),fun dx => no ⟨x,xg,dx⟩⟩)
  rw [lg] at costW
  have costV := uniform_w (by omega) d h m.1 nr (List.nodup_nil : ([] : List (Fin n)).Nodup)
    (by simp) closed cap (W := V) (fun _ iv => cr (vc iv)) (by simp)
  simp only [List.length_nil,Nat.add_zero] at costV
  let p := (Z.filter fun i => decide (indeg T i ≠ k+2)).length
  have hp : p ≤ Z.length := List.length_filter_le _ _
  obtain ⟨costZ,boundZ,limitZ⟩ := upper_charge hk order d h m.1 nr nz zr closed cap hr
  have out (i) (iz : i ∈ Z) := ((mc i).mp (jc (zj iz))).2
  have chargeZ := upper_z m.1 m.2.1 h b eq (by omega) nr nz zr na ma nu mu closed exc gx gr
    out (fun i iz => beats i (zj iz)) (fun i iz => ((mz i).mp iz).2) (by
      intro z iz x xg dx y yy arc score flex high
      obtain ⟨dx',wins,clean⟩ := good x xg
      exact fail ⟨x,gx xg,dx',y,yy,arc,score,.inr
        ⟨wins,clean,z,(out z iz).1,(out z iz).2,beats z (zj iz),flex,dx,high⟩⟩)
  have total := internal_count m.1 nr
  refine upper_arithmetic (U := (U.map (entries T R)).sum) (C := (V.map (entries T R)).sum + (W.map (entries T R)).sum)
    (u := U.length) hk hi (by omega) hr cx (by omega) (by omega) (by omega)
    hp he le ?_ costA ?_ ?_ costZ boundZ limitZ ?_
  · omega
  · omega
  · rw [show C.length-Z.length-V.length = W.length by omega,
      show C.length-Z.length = W.length+V.length by omega,Nat.mul_add]
    omega
  · dsimp only at chargeZ
    unfold p
    omega

end Spanning
