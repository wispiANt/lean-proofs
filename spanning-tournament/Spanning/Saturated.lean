module

public import Spanning.Konig
public import Spanning.MatchedSum
public import Spanning.CutScore

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

/-- Removing fewer than k further vertices leaves a backward arc in the
host. A matching of k such arcs forces equality in every detour bound. -/
theorem saturated (h : Strong D (2*k-1)) (m : Minimum T D) (hs : s.length < k)
    (cut : Sep T s X)
    (left : ∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ X v ∧ v ∉ L)
    (right : ∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) :
    ∃ M : List (Fin n × Fin n), M.length = k ∧ (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧ ∀ e ∈ M, e.1 ∉ s ∧ X e.1 ∧ e.2 ∉ s ∧ ¬ X e.2 ∧
      D e.2 e.1 ∧ (winsIn T s X e.1).length + (lossesIn T s X e.2).length = k-1 := by
  let E := fun x y => x ∉ s ∧ X x ∧ y ∉ s ∧ ¬ X y ∧ D y x
  have avoid (L R : List (Fin n)) (short : L.length + R.length < k) :
      ∃ x y, x ∉ L ∧ y ∉ R ∧ E x y := by
    have lt : (L ++ R).length < k := by rwa [List.length_append]
    obtain ⟨x,hx,xx,lx⟩ := left _ lt
    obtain ⟨y,hy,ny,ly⟩ := right _ lt
    let r := (List.finRange n).filter fun a => decide (a ∈ s ++ (L ++ R))
    have mem (a) : a ∈ r ↔ a ∈ s ∨ a ∈ L ++ R := by simp [r,List.mem_finRange]
    have nd : r.Nodup := (List.nodup_finRange n).filter _
    have sub : r ⊆ s ++ (L ++ R) := fun a ha => List.mem_append.mpr ((mem a).mp ha)
    have sz := nd.length_le_of_subset sub
    rw [List.length_append] at sz
    have rx : x ∉ r := fun f => lx (((mem x).mp f).resolve_left hx)
    have ry : y ∉ r := fun f => ly (((mem y).mp f).resolve_left hy)
    obtain ⟨b,a,hb,ha,nb,na,e⟩ := (strong_iff_cuts.mp h).2 r nd (by omega)
      (fun i => ¬ X i) y x ry rx ny (fun f => f xx)
    simp only [mem,List.mem_append,not_or] at ha hb
    exact ⟨a,b,ha.2.1,hb.2.2,ha.1,Classical.byContradiction na,hb.1,nb,e⟩
  obtain ⟨M,len,nx,ny,edges⟩ := konig avoid
  let p := fun x => (winsIn T s X x).length
  let q := fun y => (lossesIn T s X y).length
  have low (e) (_he : e ∈ M) :
      entries (rev T) (M.map Prod.fst) e.1 ≤ p e.1 ∧
      entries T (M.map Prod.snd) e.2 ≤ q e.2 := by
    constructor
    · unfold entries p
      apply List.Nodup.length_le_of_subset (nx.sublist List.filter_sublist)
      intro i hi
      obtain ⟨mem,arc⟩ := List.mem_filter.mp hi
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
      exact win_mem.mpr ⟨(edges f hf).1,(edges f hf).2.1,of_decide_eq_true arc⟩
    · unfold entries q
      apply List.Nodup.length_le_of_subset (ny.sublist List.filter_sublist)
      intro i hi
      obtain ⟨mem,arc⟩ := List.mem_filter.mp hi
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
      exact loss_mem.mpr ⟨(edges f hf).2.2.1,(edges f hf).2.2.2.1,of_decide_eq_true arc⟩
  have upper (e) (he : e ∈ M) : p e.1 + q e.2 < k := by
    obtain ⟨hx,xx,hy,ny,yx⟩ := edges e he
    exact Nat.lt_of_le_of_lt (cut_score m cut hx xx hy ny yx [] .nil (by simp)) hs
  refine ⟨M,len,nx,ny,?_⟩
  intro e he
  obtain ⟨hx,xx,hy,ny',yx⟩ := edges e he
  exact ⟨hx,xx,hy,ny',yx,(matched_sum m.1 len nx ny p q low upper e he).1⟩

end Spanning
