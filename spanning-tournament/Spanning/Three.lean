module

public import Spanning.CrossMatching
public import Spanning.CycleThree
public import Spanning.LastPath
public import Spanning.Refine
public import Spanning.Tight

@[expose] public section
namespace Spanning
variable {n : Nat} {D T : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

/-- First force the three matched heads to form a cycle. Each matched
tail already has an internal win by refinement, so no matched head can
have two internal losses. The resulting cycle forces the dual cycle. -/
private theorem matched_contradiction (opt : Optimal T D) (nd : s.Nodup)
    (hs : s.length < 3) (cut : Sep T s X)
    (win : ∀ x, x ∉ s → X x → ∃ a, a ∉ s ∧ X a ∧ T x a)
    {x i j y p q : Fin n} (nx : [x,i,j].Nodup) (ny : [y,p,q].Nodup)
    (e : Back D s X x y) (f : Back D s X i p) (g : Back D s X j q) : False := by
  have m := opt.1
  have left (u) (hu : u ∈ [x,i,j]) : ∃ v ∈ [y,p,q], Back D s X u v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact ⟨_,by simp,e⟩
    · exact ⟨_,by simp,f⟩
    · exact ⟨_,by simp,g⟩
  have right (v) (hv : v ∈ [y,p,q]) : ∃ u ∈ [x,i,j], Back D s X u v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨_,by simp,e⟩
    · exact ⟨_,by simp,f⟩
    · exact ⟨_,by simp,g⟩
  have src (u) (hu : u ∈ [x,i,j]) : u ∉ s ∧ X u := by
    obtain ⟨_,_,a,b,_⟩ := left u hu
    exact ⟨a,b⟩
  have dst (v) (hv : v ∈ [y,p,q]) : v ∉ s ∧ ¬ X v := by
    obtain ⟨_,_,_,_,a,b,_⟩ := right v hv
    exact ⟨a,b⟩
  have heads := cycle_three (rev_tournament m.1) ny (by
    intro v hv b hb c hc bv cv
    obtain ⟨u,_,us,xu,vs,yv,vu⟩ := right v hv
    obtain ⟨a,as',xa,ua⟩ := win u us xu
    obtain ⟨bs,yb⟩ := dst b hb
    obtain ⟨cs,yc⟩ := dst c hc
    have tight := tight_three m hs cut us xu vs yv vu as' xa ua bs yb bv
    exact (tight.2.2.2.2 c cs yc cv).symm)
  have tails := cycle_three m.1 nx (by
    intro u hu a ha c hc ua uc
    obtain ⟨v,hv,us,xu,vs,yv,vu⟩ := left u hu
    obtain ⟨b,hb,bv⟩ := (heads v hv).1
    obtain ⟨bs,yb⟩ := dst b hb
    obtain ⟨as',xa⟩ := src a ha
    obtain ⟨cs,xc⟩ := src c hc
    have tight := tight_three m hs cut us xu vs yv vu as' xa ua bs yb bv
    exact (tight.2.2.2.1 c cs xc uc).symm)
  have data (u v) (hu : u ∈ [x,i,j]) (hv : v ∈ [y,p,q]) (edge : Back D s X u v) :
      indeg T v = indeg T u + 1 ∧ s.length = 2 ∧ (∀ z ∈ s, T z u ∧ T v z) := by
    obtain ⟨us,xu,vs,yv,vu⟩ := edge
    obtain ⟨a,ha,ua⟩ := (tails u hu).1
    obtain ⟨b,hb,bv⟩ := (heads v hv).1
    obtain ⟨as',xa⟩ := src a ha
    obtain ⟨bs,yb⟩ := dst b hb
    obtain ⟨eq,len,all,_⟩ := tight_three m hs cut us xu vs yv vu as' xa ua bs yb bv
    exact ⟨eq,len,all⟩
  obtain ⟨eq,len,_⟩ := data x y (by simp) (by simp) e
  obtain ⟨z,hz⟩ : ∃ z, z ∈ s := by
    cases s with
    | nil => simp at len
    | cons z l => exact ⟨z,by simp⟩
  obtain ⟨⟨a,ha,xa'⟩,⟨c,hc,cx⟩⟩ := tails x (by simp)
  obtain ⟨⟨b,hb,by'⟩,⟨w,hw,yw'⟩⟩ := heads y (by simp)
  obtain ⟨v,hv,cv⟩ := left c hc
  obtain ⟨u,hu,uw⟩ := right w hw
  have zc := ((data c v hc hv cv).2.2 z hz).1
  have wz := ((data u w hu hw uw).2.2 z hz).2
  obtain ⟨xs,xx,ys,yy,yx⟩ := e
  obtain ⟨as',xa⟩ := src a ha
  obtain ⟨bs,yb⟩ := dst b hb
  obtain ⟨cs,xc⟩ := src c hc
  obtain ⟨ws,yw⟩ := dst w hw
  exact no_repair opt nd hs cut xs xx ys yy yx eq
    (last_path m.1 cut xs xx ys yy as' xa xa' bs yb by' cs xc cx ws yw yw' hz wz zc)

/-- A failed cut in T is a failed cut with exchanged sides in its dual. -/
private theorem dual_failure (bad : ¬ Crosses T s) : ¬ Crosses (rev T) s := by
  intro h
  apply bad
  intro A x y hx hy ax ay
  obtain ⟨a,b,ha,hb,na,nb,e⟩ := h (fun v => ¬ A v) y x hy hx ay (fun f => f ax)
  exact ⟨b,a,hb,ha,Classical.byContradiction nb,na,e⟩

theorem optimal_three (hn : 7 ≤ n) (d : Semicomplete D)
    (h : Strong D 5) (opt : Optimal T D) : Strong T 3 := by
  have deg := minimum_semidegree (k := 3) (by decide) hn d h opt.1
  refine strong_iff_cuts.mpr ⟨by omega,?_⟩
  intro s nd hs
  apply Classical.byContradiction
  intro bad
  obtain ⟨A,left,right,closed,win⟩ := refine_sink (k := 3)
    (rev_tournament opt.1.1) (fun x => (deg x).1) hs (dual_failure bad)
  have cut : Sep T s A := closed
  obtain ⟨x,i,j,y,p,q,nx,ny,e,f,g⟩ := cross_matching h opt.1.1 deg hs cut left right
  exact matched_contradiction opt nd hs cut win nx ny e f g

/-- The k = 3 case of Bang-Jensen–Jordán, at every admissible order. -/
theorem bangJensenJordan_three (hn : 7 ≤ n) (d : Semicomplete D) (h : Strong D 5) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 3 := by
  obtain ⟨T,opt⟩ := exists_optimal d
  exact ⟨T,opt.1.1,opt.1.2.1,optimal_three hn d h opt⟩

end Spanning
