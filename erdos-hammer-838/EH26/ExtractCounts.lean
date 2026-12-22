module

public import EH26.ExtractEdges

/-! Witness the band assumptions by grouped sample counts and individual
pair gaps for the retained drawings. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt Geo.Words.Game.Marker

variable {k d q : Nat} {P : Population k}

theorem uniform_counts (band : P.T → Nat) (inside : ∀ t, band t < q)
    (balanced : ∀ i < q, (q:Rat)*EH25.Geo.freq P.c.trees band i = P.c.trees.length)
    (f : Nat → Rat) :
    (q:Rat)*P.c.law.mean (f ∘ band) = total (List.range q) f := by
  rw [EH25.Geo.Class.law,EH25.Geo.empirical_mean]
  simp only [Function.comp_def]
  rw [Log.group _ (List.range q) band List.nodup_range
    (fun t _ => List.mem_range.mpr (inside t)),← total_mul,← total_mul]
  apply Compress.total_eq
  intro i hi
  have a := balanced i (List.mem_range.mp hi)
  have b := Rat.inv_mul_cancel (P.c.trees.length:Rat)
    (Rat.ne_of_gt (Rat.natCast_pos.mpr P.c.nt))
  rw [show (q:Rat)*((P.c.trees.length:Rat)⁻¹*(EH25.Geo.freq P.c.trees band i*f i)) =
    (P.c.trees.length:Rat)⁻¹*((q:Rat)*EH25.Geo.freq P.c.trees band i)*f i by grind, a,b,Rat.one_mul]

def Bands.of_counts (P : Population k) (hk : 8 ≤ k) (d q : Nat) (band : P.T → Nat)
    (budget : Nat → Rat) (many : 0 < q)
    (eq : P.scale * d = q) (small : (q:Rat)*mBase k*mBase k ≤ 2*(d:Rat))
    (inside : ∀ t, band t < q)
    (balanced : ∀ i < q, (q:Rat)*EH25.Geo.freq P.c.trees band i = P.c.trees.length)
    (positive : ∀ i < q, 0 ≤ budget i)
    (observed : ∀ t, P.keep t → ∃ R, Nonempty (Charges k d (P.copy t) R (budget (band t))))
    (summed : total (List.range q) budget ≤ ((Geo.g (2^d)).log2:Rat) + 1 +
    (q:Rat)*((d:Rat)/mBase k+4)) : Bands P d where
  q := q
  band := band
  budget := budget
  many := many
  scale_eq := eq
  small := small
  uniform := uniform_counts (P:=P) band inside balanced
  perTree t := by
    unfold Population.mask
    split
    · next h =>
      obtain ⟨R,⟨w⟩⟩ := observed t h
      exact Charges.perTree hk (P.valid t h).legal w
    · rw [Rat.zero_mul,Rat.zero_mul]
      exact positive _ (inside t)
  summed := summed

end EH26.Extract
