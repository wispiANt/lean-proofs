module

public import EH26.RegisterDisintegrate

/-! Produce the empirical classes and their joint law directly from
the compiled tree. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo Process
variable {I X : Type} [DecidableEq I] {a : Account X I} {q : Nat}
    {p : Pruning (X × Nat)}

private theorem available (T : Law X) : ∃ x, Occurs T x := by
  have h := T.normal
  cases e : T.atoms with
  | nil => rw [e,sumOn] at h; contradiction
  | cons a as => exact ⟨a.1,a.2,by rw [e]; simp⟩

structure Space (a : Account X I) (p : Pruning (X × Nat)) (q : Nat) where
  positive : ∀ i, 0 < a.weight i
  many : 0 < q
  grid_eq : p.xs = grid a.xs (List.range q) Prod.mk
  shared : (compile p.fresh p.xs p.pos).AtSplits
    (Separates (fun x y => a.cls x.1 = a.cls y.1))

namespace Space
variable (h : Space a p q)

include h in
theorem marginal (f : I → Rat) :
    (empirical p.xs p.pos).mean (fun z => f (a.cls z.1)) = a.law.mean f := by
  rw [Account.law,empirical_mean,empirical_mean,mapped,List.length_map]
  apply mul_cancel_p _ (Rat.natCast_pos.mpr p.pos)
  rw [Rat.mul_comm _ (p.xs.length:Rat),← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p.pos)),Rat.one_mul,h.grid_eq,
    grid_sum,grid_len,List.length_range,Rat.natCast_mul]
  simp only [total_const,List.length_range,total_mul]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr a.pos))
  grind

include h in
theorem make :
    ∃ u : Partition I (Law (X × Nat)) a.law,
    ∃ w : Joint a u.T u.law p q,
      (∀ i t, Occurs (compile p.fresh p.xs p.pos).trees (w.tree i t)) ∧
      (∀ i t, w.tree i t = t.val) := by
  let G := (compile p.fresh p.xs p.pos).trees
  obtain ⟨trees,pos,mem,real⟩ := empirical_law G
  let tag (T : Law (X × Nat)) := a.cls (Classical.choose (available T)).1
  have same (T : Law (X × Nat)) (ht : Occurs G T) (x : X × Nat) (hx : Occurs T x) :
      a.cls x.1 = tag T :=
    common (fun z => a.cls z.1) h.shared ht hx (Classical.choose_spec (available T))
  have mass (f : I → Rat) : (empirical trees pos).mean (f ∘ tag) = a.law.mean f := by
    rw [real,← h.marginal,← compiled p.fresh,← Process.marginal]
    apply congr_mean
    intro T ht
    rw [← T.constant ((f ∘ tag) T)]
    exact congr_mean _ (fun x hx => congrArg f (same T ht x hx).symm)
  let u : Partition I (Law (X × Nat)) a.law := ⟨trees,pos,tag,mass,a.full h.positive⟩
  have generated (i) (t : u.T i) : Occurs G t.val := mem _ (List.mem_filter.mp t.property).1
  let w : Joint a u.T u.law p q :=
    { many := h.many
      grid_eq := h.grid_eq
      tree := fun _ t => t.val
      all := fun f => (u.mixture f).trans (real f)
      read := fun i t z hz => (same t.val (generated i t) z hz).trans
        (of_decide_eq_true (List.mem_filter.mp t.property).2) }
  exact ⟨u,w,generated,by intro _ _; rfl⟩

theorem rows (u : Partition I (Law (X × Nat)) a.law)
    (w : Joint a u.T u.law p q) (i : I) :
    ∃ N : Nat, 0 < N ∧ ∀ t : u.T i, ∃ ys, ys.length = N ∧ Counted (w.tree i t) ys id := by
  obtain ⟨n,pn,t⟩ := repeated ((u.trees i).map (w.tree i))
  exact ⟨1*n,Nat.mul_pos (by decide) pn,fun y =>
    t 1 (by decide) _ (List.mem_map_of_mem (u.support i y))⟩

end Space
end EH26.Registers
