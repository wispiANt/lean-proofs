module

public import Spanning.FourPath
public import Spanning.HeadPair
public import Spanning.LastBridge
public import Spanning.LastPath
public import Spanning.ManyHeads
public import Spanning.OneLoss
public import Spanning.Refine
public import Spanning.TightFour

@[expose] public section
namespace Spanning
variable {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

/-- This argument includes a triangular source side. Only the opposite
side needs four vertices, so the same flip works for large cuts. -/
theorem exclude_four_cut (h : Strong D 7) (opt : OptimalAt 4 T D)
    (deg : ∀ v, 4 ≤ indeg T v)
    (ns : s.Nodup) (hs : s.length < 4)
    (minimal : ∀ r : List (Fin n), r.Nodup → r.length < s.length → Crosses T r)
    (sep : Sep T s X) (left : ∃ v, v ∉ s ∧ X v)
    (right : ∀ L : List (Fin n), L.length ≤ 3 → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) : False := by
  have m := opt.1
  have t := m.1
  obtain ⟨v,hv,xv⟩ := left
  have closed : ∀ i j, i ∉ s → j ∉ s → X i → rev T i j → X j := by
    intro i j hi hj xi ji
    exact Classical.byContradiction fun nj => t.2 i j (sep i j hi hj xi nj) ji
  obtain ⟨A,nonempty,sub,back,win⟩ :=
    refine_closed (rev_tournament t) deg hs X v hv xv closed
  have cut : Sep T s A := back
  have wins : ∀ i, i ∉ s → A i → ∃ a, a ∉ s ∧ A a ∧ T i a := win
  have large (L : List (Fin n)) (small : L.length ≤ 3) :
      ∃ j, j ∉ s ∧ ¬ A j ∧ j ∉ L := by
    obtain ⟨j,hj,nj,out⟩ := right L small
    exact ⟨j,hj,fun aj => nj (sub j aj),out⟩
  obtain ⟨L,nd,len,heads⟩ := many_heads h m hs cut nonempty large
  obtain ⟨y,ly,b,lb,c,lc,bc,by',cy⟩ := head_pair t nd len
  obtain ⟨hy,ny,x,hx,ax,yx⟩ := heads y ly
  obtain ⟨hb,nb,_⟩ := heads b lb
  obtain ⟨hc,nc,_⟩ := heads c lc
  obtain ⟨a,ha,aa,xa⟩ := wins x hx ax
  obtain ⟨eq,size,only,losses⟩ :=
    tight_four m hs cut hx ax hy ny yx ha aa xa hb nb by' hc nc cy bc
  have spare : ∃ w ∈ L, w ≠ y ∧ w ≠ b ∧ w ≠ c := by
    apply Classical.byContradiction
    intro no
    have cover : L ⊆ [y,b,c] := by
      intro w hw
      have := fun ne => no ⟨w,hw,ne⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      grind
    have := nd.length_le_of_subset cover
    simp at this
    omega
  obtain ⟨w,lw,wy,wb,wc⟩ := spare
  obtain ⟨hw,nw,i,hi,ai,wi⟩ := heads w lw
  have yw := (t.1.2 w y wy).resolve_left fun e => (losses w hw nw e).elim wb wc
  obtain ⟨j,hj,aj,ij⟩ := wins i hi ai
  have one := one_loss m hs cut hi ai hw nw wi hj aj ij hy ny yw
  obtain ⟨p,hp,ap,px⟩ := side_previous t deg hs cut hx ax
  have extra : ∃ u, u ∉ s ∧ A u ∧ u ≠ x ∧ u ≠ a :=
    ⟨p,hp,ap,fun e => t.1.1 x (e ▸ px),fun e => t.2 x a xa (e ▸ px)⟩
  obtain ⟨z,hz,u,hu,au,ux,ua,wz,zu⟩ := last_bridge t size cut hx ax ha aa xa only
    hw one extra (fun r nr lt => minimal r nr (by omega))
  have short : ∀ l ∈ [a,b,c], T x l ∧ T l y := by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨xa,cut _ y ha hy aa ny⟩
    · exact ⟨cut x _ hx hb ax nb,by'⟩
    · exact ⟨cut x _ hx hc ax nc,cy⟩
  have trio : [a,b,c].Nodup := by simp [List.nodup_cons]; grind
  have safe : ∀ l ∈ [u,w,z], l ∉ [a,b,c] := by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl ⊢
    grind
  exact no_repair opt ns hs cut hx ax hy ny yx eq
    (four_path t trio safe short (cut x w hx hw ax nw) wz zu (cut u y hu hy au ny)
      wy ux (fun e => hx (e ▸ hz)) (fun e => hy (e ▸ hz)))

end Spanning
