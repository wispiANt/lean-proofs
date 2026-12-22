module

public import EH26.Glue

/-! A discarded left tail can follow every eligible chain at the left bridge
endpoint. Cutting at the endpoint recovers both inputs. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry EH25.Geo.Cutting
open EH26.Alt (val)

variable {xs S : List Point} {d : Dir} {u : Point} {t : Rat}

def Follows (d : Dir) (u : Point) (t : Rat) (S : List Point) :=
  Homogeneous (u::S) d ∧ ∀ x ∈ S, u.x < x.x ∧ t < val d u x

open Classical in
noncomputable def tails (xs : List Point) (d : Dir) (u : Point) (t : Rat) :=
  (subsets xs).filter fun S => decide (Follows d u t S)

theorem tail_mem :
    S ∈ tails xs d u t ↔ S.Sublist xs ∧ Follows d u t S := by
  simp [tails,mem_subsets]

noncomputable def cutAt (u : Point) (l : List Point) :=
  (keep (fun x => u.x < x.x) l, (keep (fun x => x.x ≤ u.x) l).reverse)

theorem tail_bound (h : Valid xs) (d : Dir) (u : Point) (t : Rat) :
    (tails xs d u t).length * (ends xs d u t).length ≤ count xs d := by
  unfold count
  rw [← length_pairs Prod.mk,← List.length_map (f:=cutAt u)]
  apply cover (pair_nd ((subsets_nd h.order.nd).filter _) (end_nd h d u t))
  rintro ⟨S,e⟩ he
  obtain ⟨a,b⟩ := pair_iff.mp he
  obtain ⟨s,g,f⟩ := tail_mem.mp a
  obtain ⟨m,_,r,A,rfl,j⟩ := (end_mem h).mp b
  let L := A.reverse ++ [u]
  have sub : L.Sublist xs := by simpa [L] using m.reverse
  have ord : Ordered L := List.Pairwise.sublist sub h.order
  have before (x) (hx : x ∈ A.reverse) : x.x < u.x :=
    (List.pairwise_append.mp ord).2.2 x hx u (by simp)
  have left (x) (hx : x ∈ L) : x.x ≤ u.x := by
    rcases List.mem_append.mp hx with k|k
    · exact Rat.le_of_lt (before x k)
    rw [List.mem_singleton.mp k]
    exact Rat.le_refl
  have right (x) (hx : x ∈ S) : u.x < x.x := (f x hx).1
  have join : (L++S).Sublist xs := by
    apply ordered_sublist h.order
    · refine List.pairwise_append.mpr ⟨ord,List.Pairwise.sublist s h.order,?_⟩
      intro x hx y hy
      have := left x hx
      have := right y hy
      grind only
    · intro x hx
      exact (List.mem_append.mp hx).elim (fun w => sub.subset w) (fun w => s.subset w)
  have hom : Homogeneous (L++S) d := by
    rw [show L++S = A.reverse ++ u::S by simp [L]]
    apply glue _ g before right
    · intro x hx y hy
      have := j x (by simpa using hx)
      have := (f y hy).2
      grind only
    · exact hom_sub r (by intro x hx; simp at hx ⊢; exact hx.symm)
  refine List.mem_map.mpr ⟨L++S,mem_chains.mpr ⟨join,by simp [L],hom⟩,?_⟩
  unfold cutAt
  rw [keep_join L S,keep_join L S,keep_all left,keep_all right,
    keep_none (fun x hx => Rat.not_lt.mpr (left x hx)),
    keep_none (fun x hx => Rat.not_le.mpr (right x hx))]
  simp [L]

/-- The strict gap for integer logarithms absorbs rounding at the right endpoint. -/
theorem lost_bound {s : Nat} (h : Valid xs) (d : Dir) (u v : Point)
    (hu : u ∈ xs) (gap : heights xs d v (val d u v) < heights xs d u (val d u v) + s) :
    (tails xs d u (val d u v)).length * (ends xs d v (val d u v)).length ≤
    count xs d * 2^s := by
  let t := val d u v
  have le : (ends xs d v t).length ≤ (ends xs d u t).length * 2^s := by
    have top : (ends xs d v t).length ≤ 2^(heights xs d u t + s) :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) gap)
    have mem : [u] ∈ ends xs d u t := (end_mem h).mpr
      ⟨List.singleton_sublist.mpr (by simpa using hu),by simp,by simp [Homogeneous],[],rfl,by simp⟩
    have e := Nat.ne_of_gt (List.length_pos_of_mem mem)
    rw [Nat.pow_add] at top
    exact Nat.le_trans top (Nat.mul_le_mul_right _ (Nat.log2_self_le e))
  exact Nat.le_trans (Nat.mul_le_mul_left _ le)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (tail_bound h d u t))

end EH26.Splice
