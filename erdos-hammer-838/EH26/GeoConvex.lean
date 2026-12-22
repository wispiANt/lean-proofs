module

public import EH26.GeoMin
public import EH26.GeoSupport

/-! The convex-subset minimum and its finite comparison with the chain product. -/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry EH25.Geo.Cutting

open Classical in
noncomputable def convex (xs : List Point) :=
  (subsets xs).filter (fun ys => decide (ys ≠ [] ∧ Minimal ys))

noncomputable def convexCount (xs : List Point) := (convex xs).length

def RealizedF (n k : Nat) := ∃ xs, Valid xs ∧ xs.length = n ∧ convexCount xs = k

open Classical in
noncomputable def f (n : Nat) : Nat :=
  if h : ∃ k, RealizedF n k ∧ ∀ j, RealizedF n j → k ≤ j then h.choose else 0

variable {xs ys : List Point}

theorem mem_convex : ys ∈ convex xs ↔ ys.Sublist xs ∧ ys ≠ [] ∧ Minimal ys := by
  simp [convex,mem_subsets]

theorem convex_nd (h : Ordered xs) : (convex xs).Nodup :=
  List.Pairwise.sublist List.filter_sublist (subsets_nd h.nd)

theorem convex_mono (h : Ordered xs) (s : ys.Sublist xs) :
    convexCount ys ≤ convexCount xs := by
  apply cover (convex_nd (List.Pairwise.sublist s h))
  intro l hl
  obtain ⟨u,t⟩ := mem_convex.mp hl
  exact mem_convex.mpr ⟨u.trans s,t⟩

theorem count_convex (h : Ordered xs) (d : Dir) : count xs d ≤ convexCount xs := by
  apply cover (chains_nd h d)
  intro l hl
  obtain ⟨s,ne,t⟩ := mem_chains.mp hl
  exact mem_convex.mpr ⟨s,ne,chain_extreme (List.Pairwise.sublist s h) t⟩

theorem cost_convex (h : Valid xs) : cost xs ≤ (convexCount xs)^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (count_convex h.order _) (count_convex h.order _)

theorem recover {α : Type} {as bs : List α} (s : bs.Sublist as) (h : as.Nodup)
    (test : α → Bool) (ok : ∀ a ∈ as, test a = true ↔ a ∈ bs) : as.filter test = bs := by
  induction s with
  | slnil => rfl
  | @cons l r x sub ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp h
    have no : test x ≠ true := fun e => n (sub.subset ((ok x List.mem_cons_self).mp e))
    have a := ih t fun y hy => ok y (List.mem_cons_of_mem _ hy)
    simp [no,a]
  | @cons_cons l r x sub ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp h
    have yes := (ok x List.mem_cons_self).mpr List.mem_cons_self
    have a := ih t (by
      intro y hy
      have ne : y ≠ x := fun e => n (e ▸ hy)
      simpa [ne] using ok y (List.mem_cons_of_mem _ hy))
    simp [yes,a]

theorem convex_cost (h : Valid xs) : convexCount xs ≤ cost xs := by
  classical
  let merge := fun (u v : List Point) => xs.filter (fun p => decide (p ∈ u ∨ p ∈ v))
  unfold cost count
  rw [← length_pairs merge]
  apply cover (convex_nd h.order)
  intro ys hy
  obtain ⟨s,ne,t⟩ := mem_convex.mp hy
  obtain ⟨u,hu,v,hv,all⟩ := decompose (List.Pairwise.sublist s h.order) ne t
  have step {d : Dir} {l} (hl : l ∈ chains ys d) : l ∈ chains xs d := by
    obtain ⟨a,b⟩ := mem_chains.mp hl
    exact mem_chains.mpr ⟨a.trans s,b⟩
  have eq : merge u v = ys := recover s h.order.nd _ (fun p _ => by simp [all p])
  exact eq ▸ mem_pairs merge (step hu) (step hv)

theorem f_spec (n : Nat) :
    (∃ xs, Valid xs ∧ xs.length = n ∧ convexCount xs = f n) ∧
    ∀ xs, Valid xs → xs.length = n → f n ≤ convexCount xs := by
  obtain ⟨xs,h,e⟩ := valid_size n
  have m := least (P:=RealizedF n) ⟨_,xs,h,e,rfl⟩
  rw [f,dif_pos m]
  exact ⟨m.choose_spec.1,fun ys v l => m.choose_spec.2 _ ⟨ys,v,l,rfl⟩⟩

theorem f_lower (n : Nat) : n ≤ f n := by
  obtain ⟨xs,h,e,c⟩ := (f_spec n).1
  rw [← c,← e]
  exact Nat.le_trans (count_lower h.order .cup) (count_convex h.order _)

theorem f_mono {m n : Nat} (le : m ≤ n) : f m ≤ f n := by
  obtain ⟨xs,h,e,c⟩ := (f_spec n).1
  have s := List.take_sublist m xs
  rw [← c]
  exact Nat.le_trans ((f_spec m).2 _ (h.sub s) (by simp [e,Nat.min_eq_left le]))
    (convex_mono h.order s)

theorem f_le_g (n : Nat) : f n ≤ g n := by
  obtain ⟨xs,h,e,c⟩ := (g_spec n).1
  rw [← c]
  exact Nat.le_trans ((f_spec n).2 _ h e) (convex_cost h)

end EH26.Geo
