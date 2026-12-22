module

public import EH26.LawsCalibrate
public import EH26.ObserveDense

/-! The chain marginal of the auxiliary conditional draws is the
original law. Tightness follows from balance even for repeated atoms. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

variable {t i : Nat}

namespace Dense
variable (A : Dense P t i)

private theorem bound (bs : List Cell) (nd : bs.Nodup)
    (ok : ∀ c ∈ bs, ∃ x ∈ P.xs, P.square t i x = c)
    (j : Nat) (hj : Occurs A.law j) :
    total bs (fun c => A.u c * bit (c ∈ A.cells j)) ≤ 1 := by
  have e : total bs (fun c => A.u c * bit (c ∈ A.cells j)) =
      A.samples.mean (fun y => total bs (fun c => bit (c ∈ A.cells j ∧ A.lit y c))) := by
    rw [sum_mean]
    apply total_eq
    intro c hc
    obtain ⟨x,hx,rfl⟩ := ok c hc
    rw [← A.width hx]
    simp only [A.lit_iff hx]
    by_cases h : P.square t i x ∈ A.cells j
    · simp only [h,true_and,bit_yes trivial,Rat.mul_one]
    simp only [h,false_and,bit_no (show ¬False from id),Rat.mul_zero,Law.constant]
  rw [e,← A.samples.constant 1]
  apply mono
  intro a _
  exact one_hit nd _ (fun c _ z _ => A.unique a hj c z)

theorem mix_bound (f : Nat → Rat) (nf : ∀ j, 0 ≤ f j) :
    P.avg (fun x => (A.draws (P.square t i x)).mean f) ≤ A.law.mean f := by
  obtain ⟨bs,s,nd,h⟩ := Cutting.dedup (P.xs.map (P.square t i))
  have ok (c) (hc : c ∈ bs) := List.mem_map.mp (s.subset hc)
  let g (c : Cell) := (A.draws c).mean f
  have cost : P.avg (fun x => (A.draws (P.square t i x)).mean f) =
      P.avg (fun x => total bs (fun c => bit (P.square t i x = c)*g c)) := by
    apply total_eq
    intro x hx
    dsimp only
    rw [delta nd (h _ (List.mem_map_of_mem hx))]
  rw [cost,P.sum]
  have eq (c) (hc : c ∈ bs) :
      P.avg (fun x => bit (P.square t i x = c)*g c) =
        A.law.mean (fun j => A.u c * bit (c ∈ A.cells j) * f j) := by
    rw [P.scaleR,A.joint _ f (ok c hc)]
    simp only [Rat.mul_assoc]
  rw [total_eq _ _ _ eq,← sum_mean]
  apply mono
  intro j hj
  rw [total_right]
  have v := Rat.mul_le_mul_of_nonneg_right (A.bound bs nd ok j hj) (nf j)
  rwa [Rat.one_mul] at v

theorem mixture (f : Nat → Rat) (nf : ∀ j, 0 ≤ f j) (uf : ∀ j, f j ≤ 1) :
    P.avg (fun x => (A.draws (P.square t i x)).mean f) = A.law.mean f := by
  let g := fun j => 1 - f j
  have le := A.mix_bound g (fun j => by have := uf j; unfold g; grind)
  have eq (L : Law Nat) : L.mean f + L.mean g = 1 := by
    rw [← L.add]
    have e : (fun j => f j + g j) = fun _ => 1 := by funext; unfold g; grind
    rw [e,L.constant]
  have a : P.avg (fun x => (A.draws (P.square t i x)).mean f) +
      P.avg (fun x => (A.draws (P.square t i x)).mean g) = 1 := by
    rw [← P.add]
    simp only [eq,P.const]
  have := eq A.law
  have := A.mix_bound f nf
  grind

end Dense
end EH26.Observe
