module

public import EH26.RegisterPosterior

/-! Repeated-atom realizations with common denominators. The integer
clearing argument adapts ProductStock to arbitrary finite laws. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X : Type}

private theorem integral (x : Rat) (hx : 0 ≤ x) :
    (x.num.toNat:Rat) = (x.den:Rat)*x := by
  have hz := Rat.num_nonneg.mpr hx
  have e := Rat.divInt_eq_div x.num x.den
  rw [Rat.num_divInt_den,Rat.intCast_natCast,← Int.toNat_of_nonneg hz,Rat.intCast_natCast] at e
  have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero x.den_nz)
  have t := Rat.div_mul_cancel (a:=(x.num.toNat:Rat)) (Rat.ne_of_gt hp)
  rw [← e] at t
  exact t.symm.trans (Rat.mul_comm _ _)

private theorem clear (as : List (X × Rat)) (h : ∀ a ∈ as, 0 < a.2) :
    ∃ s : Nat, 0 < s ∧ ∀ d : Nat, ∃ xs : List X, (∀ x ∈ xs, ∃ p, (x,p) ∈ as) ∧
      ∀ f : X → Rat, total xs f = (d:Rat)*s*total as (fun a => a.2*f a.1) := by
  induction as with
  | nil => exact ⟨1,by decide,fun _ => ⟨[],by simp,fun _ => by rw [total,total,Rat.mul_zero]⟩⟩
  | cons a as ih =>
    obtain ⟨s,ps,c⟩ := ih (fun b hb => h b (by simp [hb]))
    have e := integral a.2 (Rat.le_of_lt (h a (by simp)))
    refine ⟨s*a.2.den,Nat.mul_pos ps (Nat.pos_of_ne_zero a.2.den_nz),fun d => ?_⟩
    obtain ⟨ys,y,t⟩ := c (d*a.2.den)
    let n := d*s*a.2.num.toNat
    refine ⟨List.replicate n a.1 ++ ys,?_,fun f => ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with m|m
      · rw [List.eq_of_mem_replicate m]
        exact ⟨a.2,List.mem_cons_self⟩
      · obtain ⟨p,hp⟩ := y x m
        exact ⟨p,List.mem_cons_of_mem _ hp⟩
    · have r : total (List.replicate n a.1) f = (n:Rat)*f a.1 := by
        rw [total_eq _ _ (fun _ => f a.1) (fun j hj => congrArg f (List.eq_of_mem_replicate hj)),
          total_const,List.length_replicate]
      rw [total_append,r,t,total]
      simp only [n,Rat.natCast_mul,e]
      grind

theorem enumerate (L : Law X) :
    ∃ s : Nat, 0 < s ∧ ∀ d : Nat, ∃ xs : List X, xs.length = d*s ∧
      (∀ x ∈ xs, Occurs L x) ∧ ∀ f : X → Rat, total xs f = ((d*s:Nat):Rat)*L.mean f := by
  obtain ⟨s,h,t⟩ := clear _ L.positive
  refine ⟨s,h,fun d => ?_⟩
  obtain ⟨xs,u,v⟩ := t d
  have z (f : X → Rat) : total xs f = ((d*s:Nat):Rat)*L.mean f := by
    rw [Law.mean,sum_total,Rat.natCast_mul,v]
  refine ⟨xs,?_,u,z⟩
  have l := z (fun _ => 1)
  rw [L.constant,total_const,Rat.mul_one,Rat.mul_one] at l
  exact Rat.natCast_inj.mp l

theorem empirical_law (L : Law X) :
    ∃ xs : List X, ∃ h : 0 < xs.length, (∀ x ∈ xs, Occurs L x) ∧
    ∀ f : X → Rat, (empirical xs h).mean f = L.mean f := by
  obtain ⟨s,hs,v⟩ := enumerate L
  obtain ⟨xs,e,u,t⟩ := v 1
  have h : 0 < xs.length := by rw [e,Nat.one_mul]; exact hs
  refine ⟨xs,h,u,fun f => ?_⟩
  rw [empirical_mean,t,← e,← Rat.mul_assoc,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h)),Rat.one_mul]

theorem repeated (ts : List (Law X)) :
    ∃ s : Nat, 0 < s ∧ ∀ d : Nat, 0 < d → ∀ T ∈ ts, ∃ xs : List X,
      xs.length = d*s ∧ Process.Counted T xs id := by
  induction ts with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons T ts ih =>
    obtain ⟨r,hr,v⟩ := enumerate T
    obtain ⟨s,hs,u⟩ := ih
    refine ⟨s*r,Nat.mul_pos hs hr,fun d hd M hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl|h
    · obtain ⟨xs,e,_,t⟩ := v (d*s)
      refine ⟨xs,by rw [e,Nat.mul_assoc],⟨by rw [e]; exact Nat.mul_pos (Nat.mul_pos hd hs) hr,?_⟩⟩
      intro f
      rw [e]
      exact (t f).symm
    · obtain ⟨xs,e,t⟩ := u (d*r) (Nat.mul_pos hd hr) M h
      exact ⟨xs,by rw [e,Nat.mul_assoc,Nat.mul_comm r s],t⟩

end EH26.Registers
