module

public import EH26.BandSlide

/-! Rank progress of translated atoms. Count the h atoms between
the two labels with both endpoints included. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {ys : List Point} {x y : Point} {h i t T R j U : Nat}

def Dominated (ys : List Point) (N : Nat) :=
  ∀ f : Point → Rat, (∀ x ∈ P.xs, 0 ≤ f x) → total ys f ≤ (N:Rat)*P.avg f

def Sorted (ys : List Point) (i : Nat) :=
  ys.Pairwise (fun a b => P.rank i a ≤ P.rank i b)

theorem second_order (s : ys ⊆ P.xs) (o : P.Sorted ys i)
    (track : ∀ a ∈ ys, ∀ b ∈ ys, P.track i a = P.track i b) :
    P.Sorted ys (i+1) := by
  apply List.Pairwise.imp_of_mem _ o
  intro a b ha hb e
  apply Rat.not_lt.mp
  intro no
  exact Rat.not_lt.mpr e ((P.together (s hb) (s ha) (track b hb a ha)).mpr no)

noncomputable def strip (i : Nat) (x y z : Point) :=
  2 * bit (P.rank i x ≤ P.rank i z ∧ P.rank i z ≤ P.rank i y)

theorem strip_le (hx : x ∈ P.xs) (hy : y ∈ P.xs) (le : P.rank i x ≤ P.rank i y) :
    P.rank i x + P.avg (P.strip i x y) ≤ P.rank i y + P.μ x + P.μ y := by
  unfold rank
  rw [← P.diagonal hx,← P.diagonal hy,← P.add,← P.add,← P.add]
  apply P.mono
  intro z hz
  have nonneg : score F i x z ≤ score F i y z := by
    by_cases e : x = y
    · rw [e]; exact Rat.le_refl
    rcases F.total (P.sub.subset hx) (P.sub.subset hy) e i with q|q
    · exact P.score_le hx hy q hz
    have := P.strict_rank hy hx q; grind
  unfold strip
  by_cases h : P.rank i x ≤ P.rank i z ∧ P.rank i z ≤ P.rank i y
  · rw [bit_yes h]
    have l : score F i x z = bit (x = z) := by
      have no : ¬ F.Precedes i z x := fun u => Rat.not_lt.mpr h.1 (P.strict_rank hz hx u)
      rw [score,if_neg no]
      rfl
    have r : score F i y z + bit (y = z) = 2 := by
      by_cases e : y = z
      · subst z; rw [self,bit_yes rfl]; grind
      rcases F.total (P.sub.subset hy) (P.sub.subset hz) e i with q|q
      · exact False.elim (Rat.not_lt.mpr h.2 (P.strict_rank hy hz q))
      rw [score,if_pos q,bit_no e,Rat.add_zero]
    grind
  rw [bit_no h]
  have := bit_nn (x = z)
  have := bit_nn (y = z)
  grind

theorem jump (sub : ys ⊆ P.xs) (o : P.Sorted ys i) (dom : P.Dominated ys (T*U))
    (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1)
    (pu : 0 < U) (pair : (x,y) ∈ slide ys (U*(R^j))) :
    2*((R^j:Nat):Rat) - 1 ≤ (T:Rat)*(P.rank i y - P.rank i x) := by
  obtain ⟨hx,hy⟩ := belongs pair
  obtain ⟨le,us,s,l,b⟩ := slide_window pair (P.rank i) o
  have c : total us (fun _ => 2) ≤ total us (P.strip i x y) := by
    apply total_le
    intro z hz
    rw [strip,bit_yes (b z hz),Rat.mul_one]
    exact Rat.le_refl
  have nn (z) (_ : z ∈ P.xs) : 0 ≤ P.strip i x y z := Rat.mul_nonneg (by decide) (bit_nn _)
  have e := Rat.le_trans (Rat.le_trans c (sub_total s (fun _ m => nn _ (sub m)))) (dom _ nn)
  rw [total_const,l,Rat.natCast_mul,Rat.natCast_mul] at e
  have u : 2*((R^j:Nat):Rat) ≤ (T:Rat)*P.avg (P.strip i x y) := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr pu)
    rw [Rat.mul_comm (T:Rat) (U:Rat),Rat.mul_assoc] at e
    rw [Rat.mul_comm (2:Rat),← Rat.mul_assoc (U:Rat) (T:Rat)]
    exact e
  have a := Rat.mul_le_mul_of_nonneg_left (P.strip_le (sub hx) (sub hy) le)
    (Rat.natCast_nonneg (a:=T))
  have := light x (sub hx)
  have := light y (sub hy)
  grind

end EH26.Band.Posterior
