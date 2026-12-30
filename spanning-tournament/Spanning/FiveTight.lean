module

public import Spanning.FiveEscape
public import Spanning.FiveHeads
public import Spanning.FiveGap

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {s F : List (Fin n)} {X : Fin n → Prop}

noncomputable def winsIn (T : Digraph n) (s : List (Fin n)) (X : Fin n → Prop)
    (x : Fin n) := (List.finRange n).filter fun a => decide (a ∉ s ∧ X a ∧ T x a)

noncomputable def lossesIn (T : Digraph n) (s : List (Fin n)) (X : Fin n → Prop)
    (y : Fin n) := (List.finRange n).filter fun b => decide (b ∉ s ∧ ¬ X b ∧ T b y)

theorem win_mem {x a : Fin n} :
    a ∈ winsIn T s X x ↔ a ∉ s ∧ X a ∧ T x a := by simp [winsIn,List.mem_finRange]

theorem loss_mem {y b : Fin n} :
    b ∈ lossesIn T s X y ↔ b ∉ s ∧ ¬ X b ∧ T b y := by simp [lossesIn,List.mem_finRange]

/-- Either a candidate head loses three internal games or the five heads
are regular. In the latter case, failure of tightness would confine every
available entry to at most three tails and force a flexible escape. -/
theorem five_tight (hn : 14 ≤ n) (h : Strong D 9) (m : Minimum T D)
    (hs : s.length < 5) (cut : Sep T s X) (left : ∃ x, x ∉ s ∧ X x)
    (wins : ∀ x, x ∉ s → X x → ∃ a, a ∉ s ∧ X a ∧ T x a)
    (nf : F.Nodup) (len : 5 ≤ F.length)
    (mem : ∀ y, y ∈ F ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x) :
    ∃ y ∈ F, ∃ x, x ∉ s ∧ X x ∧ D y x ∧ 2 ≤ (lossesIn T s X y).length ∧
      4 ≤ (winsIn T s X x).length + (lossesIn T s X y).length := by
  let P := winsIn T s X
  let Q := lossesIn T s X
  have pos (x) (hx : x ∉ s) (ax : X x) : 0 < (P x).length := by
    obtain ⟨a,ha⟩ := wins x hx ax
    exact List.length_pos_of_mem (a := a) (win_mem.mpr ha)
  have loss (y b) (hb : b ∈ F) (by' : T b y) : b ∈ Q y :=
    loss_mem.mpr ⟨((mem b).mp hb).1,((mem b).mp hb).2.1,by'⟩
  rcases five_heads m.1 nf len with ⟨y,hy,b,hb,c,hc,d,hd,nd,by',cy,dy⟩ | ⟨five,reg⟩
  · obtain ⟨_,_,x,hx,ax,e⟩ := (mem y).mp hy
    have sub : [b,c,d] ⊆ Q y := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact loss _ _ hb by'
      · exact loss _ _ hc cy
      · exact loss _ _ hd dy
    have q : 3 ≤ (Q y).length := nd.length_le_of_subset sub
    have p := pos x hx ax
    exact ⟨y,hy,x,hx,ax,e,Nat.le_trans (by decide) q,by change 4 ≤ (P x).length + (Q y).length; omega⟩
  apply Classical.byContradiction
  intro no
  have cap (y) (hy : y ∈ F) (x) (hx : x ∉ s) (ax : X x) (e : D y x) :
      (P x).length ≤ 1 ∧ (Q y).length ≤ 2 := by
    obtain ⟨b,hb,c,hc,bc,by',cy⟩ := reg y hy
    have nd : [b,c].Nodup := by simp [bc]
    have sub : [b,c] ⊆ Q y := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact loss _ _ hb by'
      · exact loss _ _ hc cy
    have q : 2 ≤ (Q y).length := nd.length_le_of_subset sub
    have p := pos x hx ax
    have lt : ¬ 4 ≤ (P x).length + (Q y).length := fun ge => no ⟨y,hy,x,hx,ax,e,q,ge⟩
    omega
  apply five_escape hn h m hs cut left nf five mem
  · intro y hy v hv nv out
    have ne : y ≠ v := fun eq => out (eq ▸ hy)
    apply (m.1.1.2 y v ne).resolve_right
    intro vy
    obtain ⟨_,_,x,hx,ax,e⟩ := (mem y).mp hy
    have le := (cap y hy x hx ax e).2
    obtain ⟨b,hb,c,hc,bc,by',cy⟩ := reg y hy
    have vb : v ≠ b := fun eq => out (eq.symm ▸ hb)
    have vc : v ≠ c := fun eq => out (eq.symm ▸ hc)
    have nd : [v,b,c].Nodup := by simp [vb,vc,bc]
    have sub : [v,b,c] ⊆ Q y := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact loss_mem.mpr ⟨hv,nv,vy⟩
      · exact loss _ _ hb by'
      · exact loss _ _ hc cy
    exact Nat.not_le_of_gt (show (Q y).length < [v,b,c].length by simp; omega)
      (nd.length_le_of_subset sub)
  · intro A na valid
    apply few_wins m.1 na
    intro x hx a ha b hb xa xb
    obtain ⟨xs,ax,y,hy,e⟩ := valid x hx
    have le := (cap y hy x xs ax e).1
    apply Classical.byContradiction
    intro ne
    have nd : [a,b].Nodup := by simp [ne]
    have sub : [a,b] ⊆ P x := by
      intro z hz
      obtain ⟨zs,az,_⟩ := valid z (by simp at hz; grind)
      exact win_mem.mpr ⟨zs,az,by simp at hz; grind⟩
    have ge : 2 ≤ (P x).length := nd.length_le_of_subset sub
    omega

end Spanning
