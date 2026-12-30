module

public import Spanning.FiveBridge
public import Spanning.FivePath
public import Spanning.FiveSpare
public import Spanning.FiveTight
public import Spanning.LastPath
public import Spanning.ManyHeads
public import Spanning.Refine

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

/-- A second flexible head w gives the fifth path. Count its losses to
other heads before charging its losses to the separator. -/
theorem exclude_five_cut (hn : 14 ≤ n) (h : Strong D 9) (opt : OptimalAt 5 T D)
    (deg : ∀ v, 5 ≤ indeg T v) (ns : s.Nodup) (hs : s.length < 5)
    (minimal : ∀ r : List (Fin n), r.Nodup → r.length < s.length → Crosses T r)
    (sep : Sep T s X) (left : ∃ v, v ∉ s ∧ X v)
    (right : ∀ L : List (Fin n), L.length ≤ 4 → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) : False := by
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
  have large (L : List (Fin n)) (small : L.length < 5) :
      ∃ j, j ∉ s ∧ ¬ A j ∧ j ∉ L := by
    obtain ⟨j,hj,nj,out⟩ := right L (by omega)
    exact ⟨j,hj,fun aj => nj (sub j aj),out⟩
  obtain ⟨F,nf,len,mem⟩ := large_heads (k := 5) h hs nonempty large
  obtain ⟨y,hy,x,xs,ax,yx,lo,total⟩ := five_tight hn h m hs cut nonempty wins nf len mem
  obtain ⟨ys,ny,_⟩ := (mem y).mp hy
  let P := winsIn T s A x
  let Q := lossesIn T s A y
  change 2 ≤ Q.length at lo
  change 4 ≤ P.length + Q.length at total
  have np : P.Nodup := (List.nodup_finRange n).filter _
  have nq : Q.Nodup := (List.nodup_finRange n).filter _
  have wp (a) : a ∈ P ↔ a ∉ s ∧ A a ∧ T x a := win_mem
  have lq (b) : b ∈ Q ↔ b ∉ s ∧ ¬ A b ∧ T b y := loss_mem
  have nd : (P ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨np,nq,?_⟩
    intro a ha b hb eq
    subst b
    exact ((lq a).mp hb).2.1 ((wp a).mp ha).2.1
  have short (l) (hl : l ∈ P ++ Q) : l ∉ s ∧ T x l ∧ T l y := by
    rcases List.mem_append.mp hl with p|q
    · obtain ⟨ls,al,xl⟩ := (wp l).mp p
      exact ⟨ls,xl,cut l y ls ys al ny⟩
    · obtain ⟨ls,nl,ly⟩ := (lq l).mp q
      exact ⟨ls,cut x l xs ls ax nl,ly⟩
  obtain ⟨limit,cost⟩ := flex_gap m cut xs ax ys ny yx _ nd short [] (by simp) (by simp)
  simp only [List.length_append,List.length_nil,Nat.add_zero] at limit cost
  obtain ⟨a,ha⟩ := wins x xs ax
  have pos := List.length_pos_of_mem ((wp a).mpr ha)
  have size : s.length = 4 := by omega
  have eq := cost (by omega)
  have loss (b) (hb : b ∈ F) (by' : T b y) : b ∈ Q :=
    (lq b).mpr ⟨((mem b).mp hb).1,((mem b).mp hb).2.1,by'⟩
  obtain ⟨w,hw,yw,B,nb,lb,beats⟩ := five_spare t nf len hy loss lo (by omega)
  obtain ⟨ws,nw,i,is',ai,wi⟩ := (mem w).mp hw
  obtain ⟨j,js,aj,ij⟩ := wins i is' ai
  let Z := s.filter fun z => decide (T z w)
  have nz : Z.Nodup := ns.filter _
  have lz (z) : z ∈ Z ↔ z ∈ s ∧ T z w := by simp [Z]
  have fresh : j ∉ B := fun hj => ((mem j).mp (beats j hj).1).2.1 aj
  have routes (l) (hl : l ∈ j :: B) : l ∉ s ∧ T i l ∧ T l w := by
    rcases List.mem_cons.mp hl with rfl|b
    · exact ⟨js,ij,cut _ w js ws aj nw⟩
    obtain ⟨fl,lw⟩ := beats l b
    obtain ⟨ls,nl,_⟩ := (mem l).mp fl
    exact ⟨ls,cut i l is' ls ai nl,lw⟩
  have budget := (flex_gap m cut is' ai ws nw wi _ (List.nodup_cons.mpr ⟨fresh,nb⟩)
    routes Z nz (fun z => (lz z).mp)).1
  rw [List.length_cons] at budget
  obtain ⟨z,hz,u,us,au,ux,up,wz,zu⟩ := five_bridge t cut xs ax ws nw np wp nz lz
    (by omega) (side_previous t deg hs cut xs ax) (fun r nr sz => minimal r nr (by omega))
  have safe (l) (hl : l ∈ [u,w,z]) : l ∉ P ++ Q := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact fun e => (List.mem_append.mp e).elim up (fun b => ((lq _).mp b).2.1 au)
    · exact fun e => (List.mem_append.mp e).elim (fun p => nw ((wp _).mp p).2.1)
        (fun q => t.2 y _ yw ((lq _).mp q).2.2)
    · exact fun e => (short _ e).1 hz
  exact no_repair opt ns hs cut xs ax ys ny yx eq
    (five_path t nd (by rw [List.length_append]; omega) safe (fun l hl => (short l hl).2)
      (cut x w xs ws ax nw) wz zu (cut u y us ys au ny)
      (fun e => t.1.1 y (e ▸ yw)) ux (fun e => xs (e ▸ hz)) (fun e => ys (e ▸ hz)))

end Spanning
