module

public import Spanning.Saturated

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

/-- Among three matched pairs at least two first endpoints have an
incoming arc. One of their two second endpoints beats the other. -/
private theorem pick_middle {M : List (Fin n × Fin n)} (t : Tournament T)
    (size : 3 ≤ M.length) (nx : (M.map Prod.fst).Nodup) (ny : (M.map Prod.snd).Nodup) :
    ∃ e ∈ M, ∃ f ∈ M, ∃ g ∈ M, T f.1 e.1 ∧ T e.2 g.2 := by
  obtain _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩ := M <;> try simp at size
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at nx ny
  let M := a :: b :: c :: r
  have ha : a ∈ M := by simp [M]
  have hb : b ∈ M := by simp [M]
  have hc : c ∈ M := by simp [M]
  have join (u v i j : Fin n × Fin n) (hu : u ∈ M) (hv : v ∈ M)
      (hi : i ∈ M) (hj : j ∈ M) (iu : T i.1 u.1) (jv : T j.1 v.1) (ne : u.2 ≠ v.2) :
      ∃ e ∈ M, ∃ f ∈ M, ∃ g ∈ M, T f.1 e.1 ∧ T e.2 g.2 := by
    rcases t.1.2 _ _ ne with uv|vu
    · exact ⟨u,hu,i,hi,v,hv,iu,uv⟩
    · exact ⟨v,hv,j,hj,u,hu,jv,vu⟩
  rcases t.1.2 _ _ nx.1.1 with ab|ba
  · rcases t.1.2 _ _ nx.1.2.1 with ac|ca
    · exact join b c a a hb hc ha ha ab ac ny.2.1.1
    · exact join a b c a ha hb hc ha ca ab ny.1.1
  · rcases t.1.2 _ _ nx.2.1.1 with bc|cb
    · exact join a c b b ha hc hb hb ba bc ny.1.2.1
    · exact join a b b c ha hb hb hc ba cb ny.1.1

private theorem separator_arcs {x y z : Fin n} (m : Minimum T D) (hs : s.length < k)
    (cut : Sep T s X) (xs : x ∉ s) (ax : X x) (ys : y ∉ s) (ny : ¬ X y) (yx : D y x)
    (score : (winsIn T s X x).length + (lossesIn T s X y).length = k-1)
    (hz : z ∈ s) : T z x ∧ T y z := by
  have t := m.1
  have zx : z ≠ x := fun eq => xs (eq ▸ hz)
  have yz : y ≠ z := fun eq => ys (eq.symm ▸ hz)
  constructor
  · apply (t.1.2 z x zx).resolve_right
    intro xz
    have dual : Sep (rev T) s (fun a => ¬ X a) :=
      fun a b ha hb na xb => cut b a hb ha (Classical.byContradiction xb) na
    have bound := cut_score (rev_minimum m) dual ys ny xs (fun h => h ax) yx [z]
      (by simp) (by simp [hz,rev,xz])
    have same {A B : Prop} {da : Decidable A} {db : Decidable B} (iff : A ↔ B) :
        @decide A da = @decide B db := by
      apply Bool.eq_iff_iff.mpr
      rw [@decide_eq_true_eq A da,@decide_eq_true_eq B db]
      exact iff
    have a : winsIn (rev T) s (fun a => ¬ X a) y = lossesIn T s X y := by
      unfold lossesIn winsIn
      apply List.filter_congr
      intro i _
      exact same Iff.rfl
    have b : lossesIn (rev T) s (fun a => ¬ X a) x = winsIn T s X x := by
      unfold lossesIn winsIn
      apply List.filter_congr
      intro i _
      apply same
      constructor <;> intro h
      · exact ⟨h.1,Classical.byContradiction h.2.1,h.2.2⟩
      · exact ⟨h.1,fun f => f h.2.1,h.2.2⟩
    rw [a,b,List.length_singleton] at bound
    omega
  · apply (t.1.2 y z yz).resolve_right
    intro zy
    have bound := cut_score m cut xs ax ys ny yx [z] (by simp) (by simp [hz,zy])
    rw [score] at bound
    simp at bound
    omega

/-- If both sides have at least k survivors, three of the saturated pairs
suffice to route the last path through a separator vertex. -/
theorem exclude_large_cut (hk : 3 ≤ k) (h : Strong D (2*k-1)) (opt : OptimalAt k T D)
    (ns : s.Nodup) (hs : s.length < k) (cut : Sep T s X)
    (left : ∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ X v ∧ v ∉ L)
    (right : ∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) : False := by
  have m := opt.1
  have t := m.1
  obtain ⟨M,len,nx,ny,edges⟩ := saturated h m hs cut left right
  obtain ⟨⟨x,y⟩,he,⟨u,v⟩,hf,⟨i,w⟩,hg,ux,yw⟩ := pick_middle t (by omega) nx ny
  obtain ⟨xs,ax,ys,ny',yx,score⟩ := edges _ he
  obtain ⟨us,au,vs,nv,vu,score'⟩ := edges _ hf
  obtain ⟨is',ai,ws,nw,wi,score''⟩ := edges _ hg
  let P := winsIn T s X x
  let Q := lossesIn T s X y
  change P.length + Q.length = k-1 at score
  have np : P.Nodup := (List.nodup_finRange n).filter _
  have nq : Q.Nodup := (List.nodup_finRange n).filter _
  have wp (a) : a ∈ P ↔ a ∉ s ∧ X a ∧ T x a := win_mem
  have lq (b) : b ∈ Q ↔ b ∉ s ∧ ¬ X b ∧ T b y := loss_mem
  have nd : (P ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨np,nq,?_⟩
    intro a ha b hb eq
    subst b
    exact ((lq a).mp hb).2.1 ((wp a).mp ha).2.1
  have short (l) (hl : l ∈ P ++ Q) : l ∉ s ∧ T x l ∧ T l y := by
    rcases List.mem_append.mp hl with p|q
    · obtain ⟨ls,al,xl⟩ := (wp l).mp p
      exact ⟨ls,xl,cut l y ls ys al ny'⟩
    · obtain ⟨ls,nl,ly⟩ := (lq l).mp q
      exact ⟨ls,cut x l xs ls ax nl,ly⟩
  obtain ⟨limit,cost⟩ := flex_gap m cut xs ax ys ny' yx _ nd short [] (by simp) (by simp)
  simp only [List.length_append,List.length_nil,Nat.add_zero] at limit cost
  have eq := cost (by omega)
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (l := s) (by omega)
  have zu := (separator_arcs m hs cut us au vs nv vu score' hz).1
  have wz := (separator_arcs m hs cut is' ai ws nw wi score'' hz).2
  change T u x at ux
  change T y w at yw
  have safe (l) (hl : l ∈ [u,w,z]) : l ∉ P ++ Q := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact fun e => (List.mem_append.mp e).elim (fun p => t.2 _ x ux ((wp _).mp p).2.2)
        (fun b => ((lq _).mp b).2.1 au)
    · exact fun e => (List.mem_append.mp e).elim (fun p => nw ((wp _).mp p).2.1)
        (fun q => t.2 y _ yw ((lq _).mp q).2.2)
    · exact fun e => (short _ e).1 hz
  exact no_repair opt ns hs cut xs ax ys ny' yx eq
    (tight_path (x := x) (y := y) (w := w) (u := u) t nd (by rw [List.length_append]; omega) safe (fun l hl => (short l hl).2)
      (cut x w xs ws ax nw) wz zu (cut u y us ys au ny')
      (fun e => t.1.1 y (e ▸ yw)) (fun e => t.1.1 x (e ▸ ux))
      (fun e => xs (e ▸ hz)) (fun e => ys (e ▸ hz)))

end Spanning
