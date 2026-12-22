module

public import EH26.ObserveChains

/-! Tight chains need not be assumed to tile. Balance and disjointness
give the density upper bound for each public ordinate directly. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

variable {i t : Nat}

theorem one_hit {l : List Cell} (nd : l.Nodup) (p : Cell → Prop)
    (h : ∀ x ∈ l, ∀ y ∈ l, p x → p y → x = y) : total l (fun x => bit (p x)) ≤ 1 := by
  by_cases e : ∃ x ∈ l, p x
  · obtain ⟨x,hx,a⟩ := e
    rw [← single nd hx]
    apply total_le
    intro y hy
    by_cases u : p y
    · rw [bit_yes (h _ hx _ hy a u)]; exact bit_le _
    rw [bit_no u]; exact bit_nn _
  have z : total l (fun x => bit (p x)) = total l (fun _ => 0) :=
    total_eq _ _ _ (fun x hx => bit_no fun q => e ⟨_,hx,q⟩)
  rw [z,total_const,Rat.mul_zero]; decide

namespace Chains
variable (A : Chains P t i)

def lit (a : Rat) (c : Cell) :=
  ∃ x ∈ P.xs, P.square t i x = c ∧ A.intervals.sees x a

theorem lit_iff {x} (hx : x ∈ P.xs) (a : Rat) :
    A.lit a (P.square t i x) ↔ A.intervals.sees x a := by
  refine ⟨?_,fun h => ⟨_,hx,rfl,h⟩⟩
  rintro ⟨y,hy,e,h⟩
  rwa [← P.constant_on_cell A.intervals hy hx e a]

theorem unique (a : Rat) {j} (hj : Occurs A.law j) (c z : Cell)
    (u : c ∈ A.cells j ∧ A.lit a c) (v : z ∈ A.cells j ∧ A.lit a z) : c = z := by
  obtain ⟨m,x,hx,rfl,s⟩ := u
  obtain ⟨n,y,hy,rfl,r⟩ := v
  rcases either (A.order _ hj) m n with e|e|e
  · exact e
  · exact False.elim (A.intervals.exclude hx hy e a s r)
  exact False.elim (A.intervals.exclude hy hx e a r s)

theorem window {x} (hx : x ∈ P.xs) :
    A.u (P.square t i x) ≤ 1 := by
  have := A.intervals.lower x hx
  have := A.intervals.upper x hx
  grind

theorem slice (a : Rat) :
    total P.xs (fun x => if A.intervals.sees x a then P.μ x/A.u (P.square t i x) else 0) ≤ 1 := by
  obtain ⟨bs,s,nd,h⟩ := Cutting.dedup (P.xs.map (P.square t i))
  let f (c : Cell) := (A.u c)⁻¹ * bit (A.lit a c)
  have cost : total P.xs (fun x =>
      if A.intervals.sees x a then P.μ x/A.u (P.square t i x) else 0) =
      P.avg (fun x => total bs (fun c => bit (P.square t i x = c)*f c)) := by
    apply total_eq
    intro x hx
    dsimp only
    rw [delta nd (h _ (List.mem_map_of_mem hx))]
    unfold f
    rw [A.lit_iff hx]
    unfold bit
    split <;> simp [Rat.div_def]
  have eq (c) (hc : c ∈ bs) :
      P.avg (fun x => bit (P.square t i x = c)*f c) =
        A.law.mean (fun j => bit (c ∈ A.cells j ∧ A.lit a c)) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (s.subset hc)
    rw [P.scaleR,A.balanced]
    unfold f
    rw [Rat.mul_comm (A.u _),Rat.mul_assoc,← Rat.mul_assoc (A.u _),
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (A.intervals.pos _ hx)),Rat.one_mul]
    unfold chance
    rw [Rat.mul_comm,← Law.scale]
    apply congr_mean
    intro j _
    unfold bit
    repeat' split <;> grind
  rw [cost,P.sum,total_eq _ _ _ eq,← sum_mean,← A.law.constant 1]
  apply mono
  intro j hj
  exact one_hit nd _ (fun x _ y _ => A.unique a hj x y)

end Chains
end EH26.Observe
