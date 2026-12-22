module

public import EH26.ParamTail

/-! Average likelihood distortion at one selected exposure. The second
moment estimate used here costs just the number of possible cells. -/

@[expose] public section
namespace EH26.Param
open Registers Erdos838.Core EH25.Geo

variable {X : Type} (xs : List X)

def distortion (e : Event X) (x : X) :=
  prob xs e.before e.cell x (e.cell x) / before xs e x

theorem distortion_pos (e : Event X) {x : X} (hx : x ∈ xs) : 0 < distortion xs e x :=
  quotient_pos (prob_p _ _ _ x hx) (prob_p _ _ _ x hx)

theorem distortion_prod (e : Event X) :
    prod xs (distortion xs e) = e.noise xs := by
  apply mul_cancel_p _ (like_p xs e.base e.cell)
  rw [Exposure.noise,gain_eq,like,← prod_mul]
  exact prod_eq _ _ _ fun x hx => Rat.div_mul_cancel (Rat.ne_of_gt (prob_p _ _ _ _ hx))

theorem distortion_sum (e : Event X) {m : Nat} (p : 0 < m)
    (cells : ∀ x ∈ xs, e.cell x < m) :
    total xs (distortion xs e) ≤ (xs.length:Rat)*m := by
  have v := Rat.natCast_pos.mpr p
  have h := EH25.Geo.ratio xs (List.range m) e.base e.cell List.nodup_range
    (fun x hx => List.mem_range.mpr (cells x hx)) (fun _ _ => (m:Rat)⁻¹)
    (fun _ _ _ _ => Rat.le_of_lt (Rat.inv_pos.mpr v))
    (fun _ _ => by rw [total_const,List.length_range,Rat.mul_inv_cancel _ (Rat.ne_of_gt v)]
                   exact Rat.le_refl)
    (fun _ _ _ _ _ => rfl)
  have u := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt v)
  rw [← total_right] at u
  apply Rat.le_trans _ u
  apply total_le
  intro x hx
  have a := prob_unit xs e.before e.cell x hx
  have b := prob_p xs e.base e.cell x hx
  apply Rat.le_of_mul_le_mul_right _ b
  unfold distortion before
  rw [Rat.div_mul_cancel (Rat.ne_of_gt b),Rat.mul_assoc,Rat.mul_comm (m:Rat),
    ← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt b),Rat.inv_mul_cancel _ (Rat.ne_of_gt v)]
  exact a

def distort (z : Event X × X) := distortion xs z.1 z.2
def loss (e : Event X) := total xs fun x => discrepancy (distortion xs e x)

theorem noise_bound (es : List (Event X)) {m W : Nat} (p : 0 < m)
    (cells : ∀ e ∈ es, ∀ x ∈ xs, e.cell x < m) (b : Nat)
    (cheap : (4+2*(b:Rat))*total es (loss xs) +
      2*((es.length:Rat)*((xs.length:Rat)*m)/(2:Rat)^b) ≤ W) :
    prod es (fun e => e.noise xs) ≤ (2:Rat)^W := by
  have v : prod es (fun e => e.noise xs) = prod (grid es xs Prod.mk) (distort xs) := by
    rw [grid_prod]
    exact prod_eq _ _ _ fun e _ => (distortion_prod xs e).symm
  rw [v]
  apply likelihood _ _ b
  · intro z hz
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact distortion_pos xs e hx
  · rw [grid_sum,grid_sum]
    have z := total_mono_bound es (fun e => total xs (distortion xs e)) _
      (fun e he => distortion_sum xs e p (cells e he))
    have a := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt (Rat.inv_pos.mpr
      (Rat.pow_pos (n:=b) (show (0:Rat) < 2 by decide))))
    change (4+2*(b:Rat))*total es (loss xs) +
      2*(total es (fun e => total xs (distortion xs e))/(2:Rat)^b) ≤ W
    rw [Rat.div_def]
    rw [Rat.div_def] at cheap
    grind

end EH26.Param
