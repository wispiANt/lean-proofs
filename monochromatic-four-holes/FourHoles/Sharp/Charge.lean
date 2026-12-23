module
public import FourHoles.Sharp.Positions
import Mathlib.Data.Finset.Max
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {H L : Finset Point} {i j k : Nat} (d : Drawing n)
noncomputable def middle (L : Finset Point) (x : Span H) :=
  L.filter fun a => x.lo 0 < a 0 ∧ a 0 < x.hi 0

theorem gapSigns {x : Span H} {y : Span L} (h : Higher x y)
    (ik : i < k) (kn : k < n) (a : d.p i ∈ L) (b : d.p k ∈ L)
    (inside : ∀ j, i < j → j < k → d.p j ∈ H) : HighGap d i k := by
  have u := (y.bounds _ a).1
  have v := (y.bounds _ b).2
  constructor
  · intro j ij jk
    have c := inside j ij jk
    have l := d.sorted ij (jk.trans kn)
    have r := d.sorted jk kn
    obtain ⟨f,g⟩ := x.bounds _ c
    have t := h.2 _ a _ b (d.sorted ik kn) (l.trans_le g) (f.trans_lt r) _ c
    unfold Drawing.up Turn
    rw [swapLast]
    exact not_lt.mpr (neg_nonpos.mpr t.le)
  · intro j l ij jl lk
    have p := h.1 _ (inside j ij (jl.trans lk)) _ (inside l (ij.trans jl) lk)
      (d.sorted jl (lk.trans kn)) ((d.sorted (jl.trans lk) kn).trans_le v)
      (u.trans_lt (d.sorted (ij.trans jl) (lk.trans kn))) _ a
    unfold Turn at p
    rwa [rotate] at p
  · intro j l ij jl lk
    exact h.1 _ (inside j ij (jl.trans lk)) _ (inside l (ij.trans jl) lk)
      (d.sorted jl (lk.trans kn)) ((d.sorted (jl.trans lk) kn).trans_le v)
      (u.trans_lt (d.sorted (ij.trans jl) (lk.trans kn))) _ b

theorem lowerNext {x : Span H} {y : Span L} (h : Higher x y)
    (eq : H ∪ L = d.R ∪ d.B) (dis : Disjoint H L) (lo : Bottom d)
    (jn : j < n) (p : d.p j ∈ middle H y) : j+1 < n ∧ d.p (j+1) ∈ L := by
  obtain ⟨ph,a,b⟩ := Finset.mem_filter.mp p
  have sub : L ⊆ d.R ∪ d.B := by rw [←eq]; exact Finset.subset_union_right
  obtain ⟨u,eu⟩ := d.idx (sub y.left)
  obtain ⟨v,ev⟩ := d.idx (sub y.right)
  let before := (Finset.range j).filter fun i => d.p i ∈ L
  let after := (Finset.range n).filter fun i => j < i ∧ d.p i ∈ L
  have hb : before.Nonempty := by
    refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((d.ordered u jn).mp ?_),?_⟩⟩
    · rwa [eu]
    · rw [eu]; exact y.left
  have ha : after.Nonempty := by
    refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v,(d.ordered jn v).mp ?_,?_⟩⟩
    · rwa [ev]
    · rw [ev]; exact y.right
  obtain ⟨i,hi,last⟩ := Finset.exists_max_image before id hb
  obtain ⟨k,hk,first⟩ := Finset.exists_min_image after id ha
  obtain ⟨ij,li⟩ := Finset.mem_filter.mp hi
  obtain ⟨kn,jk,lk⟩ := Finset.mem_filter.mp hk
  simp only [Finset.mem_range] at ij kn
  have between : ∀ l, i < l → l < k → d.p l ∈ H := by
    intro l il lk'
    have t := d.mem (lk'.trans kn)
    rw [←eq] at t
    apply (Finset.mem_union.mp t).resolve_right
    intro pl
    rcases lt_trichotomy l j with g|g|g
    · exact il.not_ge (last l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr g,pl⟩))
    · subst l; exact Finset.disjoint_left.mp dis ph pl
    exact lk'.not_ge (first l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lk'.trans kn),g,pl⟩))
  have small := oneGap d lo (gapSigns d h (ij.trans jk) kn li lk between) kn
  rw [show j+1 = k by omega]
  exact ⟨kn,lk⟩

theorem countGap {x : Span H} {y : Span L} (h : Higher x y)
    (eq : H ∪ L = d.R ∪ d.B) (dis : Disjoint H L) (lo : Bottom d) :
    (middle H y).card ≤ (middle L x).card + 1 := by
  let T := (middle H y).erase x.hi
  have sub : H ⊆ d.R ∪ d.B := by rw [←eq]; exact Finset.subset_union_left
  have data : ∀ p ∈ T, d.index p < n ∧ d.p (d.index p) = p ∧
      d.index p+1 < n ∧ d.p (d.index p+1) ∈ middle L x := by
    intro p hp
    obtain ⟨ne,u⟩ := Finset.mem_erase.mp hp
    have ph := (Finset.mem_filter.mp u).1
    obtain ⟨a,b⟩ := d.idx (sub ph)
    obtain ⟨c,l⟩ := lowerNext d h eq dis lo a (by rwa [b])
    obtain ⟨z,e⟩ := d.idx (sub x.right)
    have il : d.index p < d.index x.hi := by
      rw [←d.ordered a z,b,e]
      exact lt_of_le_of_ne (x.bounds _ ph).2 (fun t => ne (d.strictX (sub ph) (sub x.right) t))
    have nj : d.index p+1 ≠ d.index x.hi := by
      intro t
      rw [t,e] at l
      exact Finset.disjoint_left.mp dis x.right l
    refine ⟨a,b,c,Finset.mem_filter.mpr ⟨l,?_,?_⟩⟩
    · have t := d.sorted (Nat.lt_succ_self (d.index p)) c
      rw [b] at t
      exact (x.bounds _ ph).1.trans_lt t
    · rw [←e]
      exact d.sorted (by omega) z
  have bound : T.card ≤ (middle L x).card := by
    apply Finset.card_le_card_of_injOn (fun p => d.p (d.index p+1))
    · exact fun p hp => (data p hp).2.2.2
    intro p hp q hq e
    obtain ⟨_,a,b,_⟩ := data p hp
    obtain ⟨_,c,g,_⟩ := data q hq
    have same := congrArg d.index e
    rw [d.idxP b,d.idxP g] at same
    exact a.symm.trans ((congrArg d.p (Nat.succ.inj same)).trans c)
  have t : middle H y ⊆ insert x.hi T := by
    intro p hp
    by_cases g : p = x.hi
    · exact Finset.mem_insert.mpr (.inl g)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨g,hp⟩))
  exact (Finset.card_le_card t).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right bound _))
end FourHoles.CornerGeometry
