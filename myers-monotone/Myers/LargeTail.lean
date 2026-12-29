module

public import Myers.LargeCenter
public import Myers.LargeRatio

@[expose] public section

namespace Myers.K7
open Rect

theorem fivehalf_mid (o : Bool) (s l : ℕ) (hs : 15 ≤ s) (hl : 1 ≤ l) :
    5 * R s l * R (s+o.toNat) l ≤ 2 * excess o s (2*l+1) l := by
  have hu := central_U o s (2*l+1) l (by omega) (by omega) le_rfl
  rw [central_Z o s (2*l+1) l (by omega) le_rfl,
      U_step o s (2*l+1) (step_R s (2*l+1) l (by omega) (by omega)),
      Q,ite_eq_left (by omega : l+1 ≤ 2*l+1), show 2*l+1-(l+1)=l by omega] at hu
  have he := I_excess o s (2*l+1) l (by omega)
  rw [I_top_R,show 2*l+1-l=l+1 by omega] at he
  have hm := fivehalf_ratio o s l hs hl
  unfold B at hm
  have hr := congrArg (fun n : ℕ => (n : ℚ)) he
  push_cast at hr
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  cases o <;> simp at hm hu hr ⊢ <;> linarith only [hm,hu,hr]

theorem tail_one (o : Bool) (s h : ℕ) (hs : 15 ≤ s) (hh : 2 ≤ h) :
    R (s+o.toNat) 1 ≤ w s h := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  refine le_trans ?_ (w_mono s hh)
  rw [R,w_choose,w_choose,← Nat.choose_symm_add,← Nat.choose_symm_add (a:=2) (b:=s),
    Nat.choose_one_right,Nat.choose_two_right]
  have : o.toNat ≤ 1 := by cases o <;> decide
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),show 2+s-1=s+1 by omega]
  nlinarith

/-- Keep the distance from the right endpoint fixed, so the
missing tail is smallest at odd height 2*l+1. -/
theorem large_tail (o : Bool) (s h : ℕ) (hs : 15 ≤ s) (hh : 2 ≤ h) :
    Rect.Tail o s h (h/2+1) := by
  refine ⟨by omega,by omega,tail_one o s h hs hh,?_⟩
  intro i hi hi'
  have he := I_excess o s h (h-i) (by omega)
  rw [show h-(h-i)=i by omega] at he
  have hm := (fivehalf_mid o s (h-i) hs (by omega)).trans
    (Nat.mul_le_mul_left 2 (excess_mono o s h (2*(h-i)+1) (h-i) (by omega) (by omega)))
  rw [Q,ite_eq_left hi'.le,he]
  omega

end Myers.K7
