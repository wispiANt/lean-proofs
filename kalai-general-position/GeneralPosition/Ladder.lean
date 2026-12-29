module

public import GeneralPosition.Blend
public import GeneralPosition.Credit

@[expose] public section

namespace Cascade.Scalar

abbrev Ladder := List (ℕ × ℕ × ℕ × ℕ × List ℕ)

def top (a : ℕ) : Ladder → ℕ
  | [] => a
  | (_,b,_,_,_)::_ => b

def bill : Ladder → ℕ × ℕ
  | [] => (0,0)
  | (_,_,P,Q,_)::ls => ((bill ls).1+P,(bill ls).2+Q)

def ladder (c an ad a : ℕ) : Ladder → Bool
  | [] => true
  | (k,b,P,Q,us)::ls =>
    decide (2 ≤ k ∧ k ≤ c+1 ∧ b*b*an ≤ k*(k-1)*top a ls*grid*ad) &&
      discounts c k an ad (top a ls) P us 2 Q && ladder c an ad a ls

theorem blend_add (D P Q R S : ℕ) (x : ℝ) :
    blend D x (P+R) (Q+S) = blend D x P Q + blend D x R S := by
  unfold blend
  push_cast
  ring

end Cascade.Scalar

namespace Cascade.Failure
open Scalar Finset
variable {d r k c an ad a : ℕ} {f : Failure d r k}
    {t m x : ℝ} {ls : Ladder}

theorem climb (hc : 1 ≤ c) (hd : 0 < ad) (he : ad*x = an*t) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hD : x ≤ transverse f.X f.x)
    (hs : f.Credit c t m (amount a x*t)) (h : ladder c an ad a ls = true) :
    let price := m+blend (transverse f.X f.x) x (bill ls).1 (bill ls).2
    let b := amount (top a ls) x
    f.Credit c (t+ls.length) price (b*t) ∧ (ls ≠ [] → f.Paid c (t+ls.length) price b) := by
  induction ls with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,add_zero,bill,blend,mul_zero,zero_div,top]
    exact ⟨hs,fun h => False.elim (h rfl)⟩
  | cons step ls ih =>
    obtain ⟨j,b,P,Q,us⟩ := step
    simp only [ladder,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hj,hjc,hb⟩,hp⟩,hl⟩ := h
    have hcost := (discounts_sound he ht hx hD hd le_rfl hp).price hj hjc
    have hpaid : f.Paid c (t+ls.length+1)
        (m+blend (transverse f.X f.x) x (bill ls).1 (bill ls).2+
          blend (transverse f.X f.x) x P Q) (amount b x) := Credit.spend (ih hl).1 hc
      (blend_nn hx hD) hcost (amount_sq he ht hx hd hb)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,bill,top,blend_add,← add_assoc]
    refine ⟨?_,fun _ => hpaid⟩
    rw [mul_comm (amount b x)]
    exact hpaid.earn (amount_nn _ hx) (by linarith [Nat.cast_nonneg (α := ℝ) ls.length])

theorem climb_last (hc : 1 ≤ c) (hd : 0 < ad) (he : ad*x = an*t) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hD : x ≤ transverse f.X f.x)
    (hs : f.Credit c t m (amount a x*t)) (h : ladder c an ad a ls = true)
    (hne : ls ≠ []) (hlen : ls.length ≤ 12) (hb : grid ≤ top a ls) :
    f.Paid c (t+12) (m+blend (transverse f.X f.x) x (bill ls).1 (bill ls).2) x := by
  intro J Y L hl hg hf hn hj hm i hi S hS
  have hu : (ls.length:ℝ) ≤ 12 := by exact_mod_cast hlen
  have hh := (climb hc hd he ht hx hD hs h).2 hne hl hg hf (by linarith) hj hm i hi S hS
  have he' : x ≤ amount (top a ls) x := by
    rw [amount,le_div_iff₀ grid_pos,mul_comm x]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hx
  exact ⟨he'.trans hh.1,he'.trans_lt hh.2⟩

end Cascade.Failure
