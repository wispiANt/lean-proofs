module

public import Shen.Structure.Correction.Region
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset
open scoped Classical
variable {r s d : ℕ}

def two (cell : Fin r → Word s d) (U V : Word s d) : Finset (Fin r) :=
  univ.filter fun i => cell i = U ∨ cell i = V

theorem mem_two {cell : Fin r → Word s d} {U V : Word s d} {i : Fin r} :
    i ∈ two cell U V ↔ cell i = U ∨ cell i = V := by simp [two]

/-- Closed even lists of S-edges in the cells U,V are sums of admissible squares. -/
def Loops (cell : Fin r → Word s d) (G : Corner r → Prop) (S : Fin r → Fin r → Prop)
    (U V : Word s d) : Prop :=
  ∀ E : List (Fin r × Fin r), (∀ p ∈ E, p.1 ∈ two cell U V ∧ p.2 ∈ two cell U V ∧ S p.1 p.2) →
    (∀ v, (E.map fun p => (if p.1 = v then (1:ℤ) else 0) - if p.2 = v then 1 else 0).sum = 0) →
    Even E.length → (E.map fun p => arc p.1 p.2).sum ∈ inside G (two cell U V) (206 * E.length)

/-- The local facts which suffice for an integral filling of a circulation. -/
structure Filler (cell : Fin r → Word s d) (G : Corner r → Prop) (S : Fin r → Fin r → Prop) :
    Prop where
  flip : ∀ q, G q → G (Crossing.flip q)
  symm : ∀ i j, S i j → S j i
  conn : ∀ U i j, ∃ v, cell v = U ∧ S i v ∧ S j v
  quad : ∀ q : Fin 4 → Word s d, Near (q 0) (q 1) → Near (q 1) (q 2) → Near (q 2) (q 3) →
    Near (q 3) (q 0) → ∃ (b : Fin 4 → Fin r) (S' : Fin r → Fin r → Prop),
      (∀ i j, S i j → S' i j) ∧ (∀ i j, S' i j → S' j i) ∧ (∀ t, cell (b t) = q t) ∧
      (S' (b 0) (b 1) ∧ S' (b 1) (b 2) ∧ S' (b 2) (b 3) ∧ S' (b 3) (b 0)) ∧
      (Loops cell G S' (q 0) (q 1) ∧ Loops cell G S' (q 1) (q 2) ∧
        Loops cell G S' (q 2) (q 3) ∧ Loops cell G S' (q 3) (q 0)) ∧
      corners (b 0,b 2,b 1,b 3) ∈ inside G (region cell q) 1

/-- One root in each cell, short paths to it, and a triangle at it. -/
structure Frame (cell : Fin r → Word s d) (S : Fin r → Fin r → Prop) where
  root : Word s d → Fin r
  link : Fin r → Fin r
  mid : Word s d → Word s d → Fin r
  a : Word s d → Fin r
  b : Word s d → Fin r
  root_cell : ∀ U, cell (root U) = U
  link_cell : ∀ i, cell (link i) = cell i
  link_in : ∀ i, S i (link i)
  link_out : ∀ i, S (root (cell i)) (link i)
  mid_symm : ∀ U V, mid U V = mid V U
  mid_cell : ∀ U V, cell (mid U V) = U ∨ cell (mid U V) = V
  mid_in : ∀ U V, S (root U) (mid U V)
  a_cell : ∀ U, cell (a U) = U
  b_cell : ∀ U, cell (b U) = U
  h1 : ∀ U, S (root U) (a U)
  h2 : ∀ U, S (a U) (b U)
  h3 : ∀ U, S (root U) (b U)

variable {cell : Fin r → Word s d} {G : Corner r → Prop} {S : Fin r → Fin r → Prop}

theorem Filler.frame (H : Filler cell G S) (i₀ : Fin r) : Nonempty (Frame cell S) := by
  choose root hr _ _ using fun U => H.conn U i₀ i₀
  choose link l1 l2 l3 using fun i => H.conn (cell i) i (root (cell i))
  have mids (e : Sym2 (Word s d)) : ∃ v, ∀ U V, e = s(U,V) →
      (cell v = U ∨ cell v = V) ∧ S (root U) v ∧ S (root V) v := by
    induction e with
    | _ U V =>
      obtain ⟨v,h1,h2,h3⟩ := H.conn U (root U) (root V)
      refine ⟨v,fun U' V' he => ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨.inl h1,h2,h3⟩
      · exact ⟨.inr h1,h3,h2⟩
  choose mid hm using mids
  choose a a1 a2 _ using fun U => H.conn U (root U) (root U)
  choose b b1 b2 b3 using fun U => H.conn U (root U) (a U)
  exact ⟨⟨root,link,fun U V => mid s(U,V),a,b,hr,l1,l2,l3,
    fun U V => by rw [Sym2.eq_swap],fun U V => (hm _ U V rfl).1,fun U V => (hm _ U V rfl).2.1,
    a1,b1,a2,b3,b2⟩⟩

theorem Loops.mono {S' : Fin r → Fin r → Prop} {U V : Word s d} (h : Loops cell G S' U V)
    (hs : ∀ i j, S i j → S' i j) : Loops cell G S U V :=
  fun E hE => h E fun p hp => ⟨(hE p hp).1,(hE p hp).2.1,hs _ _ (hE p hp).2.2⟩

theorem Filler.loops (H : Filler cell G S) {U V : Word s d} (h : Near U V) :
    Loops cell G S U V := by
  obtain ⟨b,S',h1,_,_,_,h2,_⟩ := H.quad ![U,V,U,V] h h.symm h h.symm
  exact Loops.mono h2.1 h1

theorem inside_subset {Z Z' : Finset (Fin r)} (h : Z ⊆ Z') (n : ℕ) :
    inside G Z n ⊆ inside G Z' n := by
  intro F hF
  refine Span.mono hF fun v => ?_
  by_cases hv : v ∈ Z
  · simp [hv,h hv]
  · simp [hv]

namespace Frame
variable (R : Frame cell S)

def spoke (i : Fin r) : Chain r := arc i (R.link i) + arc (R.link i) (R.root (cell i))
def pass (U V : Word s d) : Chain r := arc (R.root U) (R.mid U V) + arc (R.mid U V) (R.root V)
def tri (U : Word s d) : Chain r :=
  arc (R.root U) (R.a U) + arc (R.a U) (R.b U) + arc (R.b U) (R.root U)

theorem pass_anti (U V : Word s d) : R.pass V U = -R.pass U V := by
  unfold pass
  rw [R.mid_symm V U,arc_rev (R.root U) (R.mid U V),arc_rev (R.mid U V) (R.root V)]
  abel

/-- One side of a loop of four cells, in both parities. -/
theorem side {S' : Fin r → Fin r → Prop} (h : ∀ i j, S i j → S' i j)
    (hs : ∀ i j, S' i j → S' j i) {U V : Word s d}
    (L : Loops cell G S' U V) {b b' w w' : Fin r} (hb : cell b = U) (hb' : cell b' = V)
    (hw : cell w = U) (hw' : cell w' = V) (bb : S' b b') (e1 : S (R.root U) w) (e2 : S b w)
    (e3 : S (R.root V) w') (e4 : S b' w') :
    R.pass U V + (arc (R.root V) w' + arc w' b') - arc b b' - (arc (R.root U) w + arc w b) +
        R.tri V ∈ inside G (two cell U V) 2060 ∧
    R.pass U V + (arc (R.root V) w' + arc w' b') - arc b b' - (arc (R.root U) w + arc w b) -
        R.tri U ∈ inside G (two cell U V) 2060 := by
  have m1 := h _ _ (R.mid_in U V)
  have m2 : S' (R.mid U V) (R.root V) := by
    rw [R.mid_symm]; exact hs _ _ (h _ _ (R.mid_in V U))
  constructor
  · have L := L [(R.root U,R.mid U V),(R.mid U V,R.root V),(R.root V,w'),(w',b'),(b',b),
      (b,w),(w,R.root U),(R.root V,R.a V),(R.a V,R.b V),(R.b V,R.root V)] ?_ ?_ (by exact ⟨5,rfl⟩)
    · convert L using 1
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pass,tri]
      rw [arc_rev b b',arc_rev w b,arc_rev (R.root U) w]
      abel
    · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
        mem_two,R.root_cell,R.a_cell,R.b_cell,true_or,or_true,true_and,hb,hb',hw,hw']
      exact ⟨⟨R.mid_cell _ _,m1⟩,⟨R.mid_cell _ _,m2⟩,h _ _ e3,hs _ _ (h _ _ e4),hs _ _ bb,
        h _ _ e2,hs _ _ (h _ _ e1),h _ _ (R.h1 _),h _ _ (R.h2 _),hs _ _ (h _ _ (R.h3 _))⟩
    · intro v
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      ring
  · have L := L [(R.root U,R.mid U V),(R.mid U V,R.root V),(R.root V,w'),(w',b'),(b',b),
      (b,w),(w,R.root U),(R.root U,R.b U),(R.b U,R.a U),(R.a U,R.root U)] ?_ ?_ (by exact ⟨5,rfl⟩)
    · convert L using 1
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pass,tri]
      rw [arc_rev b b',arc_rev w b,arc_rev (R.root U) w,arc_rev (R.b U) (R.root U),
        arc_rev (R.a U) (R.b U),arc_rev (R.root U) (R.a U)]
      abel
    · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
        mem_two,R.root_cell,R.a_cell,R.b_cell,true_or,or_true,true_and,hb,hb',hw,hw']
      exact ⟨⟨R.mid_cell _ _,m1⟩,⟨R.mid_cell _ _,m2⟩,h _ _ e3,hs _ _ (h _ _ e4),hs _ _ bb,
        h _ _ e2,hs _ _ (h _ _ e1),h _ _ (R.h3 _),hs _ _ (h _ _ (R.h2 _)),
        hs _ _ (h _ _ (R.h1 _))⟩
    · intro v
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      ring

variable (H : Filler cell G S)
include H

theorem mid_out (U V : Word s d) : S (R.mid U V) (R.root V) := by
  rw [R.mid_symm]; exact H.symm _ _ (R.mid_in V U)

theorem edge_fill {i j : Fin r} (h : S i j) (hn : Near (cell i) (cell j)) :
    arc i j - R.spoke i + R.spoke j - R.pass (cell i) (cell j) + R.tri (cell i) ∈
      inside G (two cell (cell i) (cell j)) 2060 := by
  have L := H.loops hn [(i,j),(R.root (cell i),R.link i),(R.link i,i),(j,R.link j),
    (R.link j,R.root (cell j)),(R.root (cell j),R.mid (cell i) (cell j)),
    (R.mid (cell i) (cell j),R.root (cell i)),(R.root (cell i),R.a (cell i)),
    (R.a (cell i),R.b (cell i)),(R.b (cell i),R.root (cell i))] ?_ ?_ (by exact ⟨5,rfl⟩)
  · convert L using 1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spoke,pass,tri]
    rw [arc_rev i (R.link i),arc_rev (R.link i) (R.root (cell i)),
      arc_rev (R.mid (cell i) (cell j)) (R.root (cell j)),
      arc_rev (R.root (cell i)) (R.mid (cell i) (cell j))]
    abel
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      mem_two,R.root_cell,R.link_cell,R.a_cell,R.b_cell,true_or,or_true,true_and]
    exact ⟨h,R.link_out i,H.symm _ _ (R.link_in i),R.link_in j,H.symm _ _ (R.link_out j),
      ⟨R.mid_cell _ _,H.symm _ _ (R.mid_out H _ _)⟩,⟨R.mid_cell _ _,H.symm _ _ (R.mid_in _ _)⟩,
      R.h1 _,R.h2 _,H.symm _ _ (R.h3 _)⟩
  · intro v
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

theorem tri_sub {U V : Word s d} (hn : Near U V) :
    R.tri U - R.tri V ∈ inside G (two cell U V) 1236 := by
  have L := H.loops hn [(R.root U,R.a U),(R.a U,R.b U),(R.b U,R.root U),
    (R.root V,R.b V),(R.b V,R.a V),(R.a V,R.root V)] ?_ ?_ (by exact ⟨3,rfl⟩)
  · convert L using 1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,tri]
    rw [arc_rev (R.b V) (R.root V),arc_rev (R.a V) (R.b V),arc_rev (R.root V) (R.a V)]
    abel
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      mem_two,R.root_cell,R.a_cell,R.b_cell,true_or,or_true,true_and]
    exact ⟨R.h1 _,R.h2 _,H.symm _ _ (R.h3 _),R.h3 _,H.symm _ _ (R.h2 _),H.symm _ _ (R.h1 _)⟩
  · intro v
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

theorem tri_two (hs : 0 < s) (U : Word s d) :
    R.tri U + R.tri U ∈ inside G (two cell U U) 1236 := by
  have L := H.loops (near_self hs U) [(R.root U,R.a U),(R.a U,R.b U),(R.b U,R.root U),
    (R.root U,R.a U),(R.a U,R.b U),(R.b U,R.root U)] ?_ ?_ (by exact ⟨3,rfl⟩)
  · convert L using 1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,tri]
    abel
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      mem_two,R.root_cell,R.a_cell,R.b_cell,or_self,true_and]
    exact ⟨R.h1 _,R.h2 _,H.symm _ _ (R.h3 _),R.h1 _,R.h2 _,H.symm _ _ (R.h3 _)⟩
  · intro v
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

theorem quad_fill (q : Fin 4 → Word s d) (n0 : Near (q 0) (q 1)) (n1 : Near (q 1) (q 2))
    (n2 : Near (q 2) (q 3)) (n3 : Near (q 3) (q 0)) :
    R.pass (q 0) (q 1) + R.pass (q 1) (q 2) + R.pass (q 2) (q 3) + R.pass (q 3) (q 0) ∈
      inside G (region cell q) 8241 := by
  obtain ⟨b,S',h,hs,hb,⟨b0,b1,b2,b3⟩,⟨l0,l1,l2,l3⟩,sq⟩ := H.quad q n0 n1 n2 n3
  choose w w1 w2 w3 using fun t => H.conn (q t) (R.root (q t)) (b t)
  have F := inside_filtration H.flip (region cell q)
  have sub (t u : Fin 4) : two cell (q t) (q u) ⊆ region cell q := by
    intro i hi
    rcases mem_two.mp hi with h|h
    · exact mem_filter.mpr ⟨mem_univ _,t,h⟩
    · exact mem_filter.mpr ⟨mem_univ _,u,h⟩
  have k0 := inside_subset (G := G) (sub 0 1) _ (R.side h hs l0 (hb 0) (hb 1) (w1 0) (w1 1) b0
    (w2 0) (w3 0) (w2 1) (w3 1)).1
  have k1 := inside_subset (G := G) (sub 1 2) _ (R.side h hs l1 (hb 1) (hb 2) (w1 1) (w1 2) b1
    (w2 1) (w3 1) (w2 2) (w3 2)).2
  have k2 := inside_subset (G := G) (sub 2 3) _ (R.side h hs l2 (hb 2) (hb 3) (w1 2) (w1 3) b2
    (w2 2) (w3 2) (w2 3) (w3 3)).1
  have k3 := inside_subset (G := G) (sub 3 0) _ (R.side h hs l3 (hb 3) (hb 0) (w1 3) (w1 0) b3
    (w2 3) (w3 3) (w2 0) (w3 0)).2
  refine F.plus (F.add (F.add k0 k1) (F.add k2 k3)) sq ?_ (by norm_num)
  simp only [corners]
  abel

end Frame
end BrualdiShen.Crossing
