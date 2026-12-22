module

public import EH26.EnumField

/-! Reduction to a power basis without a Euclidean algorithm on
rational lists. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {x y : R}

theorem reduce {q : Z} (m : Minimal x q) (p : Z) :
    ∃ s : Z, s.length < q.length ∧ ∃ b : Int, b ≠ 0 ∧ val s x = cast b * val p x := by
  induction e : p.length using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases l : p.length < q.length
    · exact ⟨p,l,1,by decide,by rw [cast_one,Semiring.one_mul]⟩
    have := nonempty m.1
    obtain ⟨u,a,rfl⟩ := split_last (p:=p) (by omega)
    obtain ⟨v,b,rfl⟩ := split_last (p:=q) this
    simp only [List.length_append,List.length_cons,List.length_nil] at l e
    let t := u.length - v.length
    let r := zadd (zscale b u) (zscale (-a) (shift v t))
    have len : (shift v t).length = u.length := by rw [shift_len]; unfold t; omega
    have lr : r.length < n := by
      unfold r; rw [add_length,scale_length,scale_length,len]; omega
    obtain ⟨s,k,d,nz,f⟩ := ih _ lr r rfl
    refine ⟨s,k,d*b,Int.mul_ne_zero nz (leading m),?_⟩
    have z := shift_val (v ++ [b]) t x
    rw [m.1.2,shift_last,last,len] at z
    rw [f,cast_mul,last]
    unfold r
    rw [add_val,scale_val,scale_val,cast_neg]
    grind

theorem read_int (x : R) (n : Nat) (p : Z) (l : p.length ≤ n) :
    ∃ v : Vec n, read x n v = val p x := by
  induction n generalizing p with
  | zero =>
    have := List.length_eq_zero_iff.mp (by omega : p.length = 0)
    subst p
    exact ⟨fun _ => 0,(nil x).symm⟩
  | succ n ih =>
    cases p with
    | nil => exact ⟨fun _ => 0,(read_zero ..).trans (nil _).symm⟩
    | cons a p =>
      obtain ⟨v,e⟩ := ih p (by simp at l; exact l)
      refine ⟨Fin.cases (a:Rat) v,?_⟩
      rw [read,cons]
      simp only [Fin.cases_zero,Fin.cases_succ,e]
      rfl

theorem coordinates {q : Z} (m : Minimal x q) (u : In x y) :
    ∃ v : Vec (q.length - 1), read x (q.length - 1) v = y := by
  obtain ⟨p,a,w,e⟩ := u
  obtain ⟨s,l,b,z,f⟩ := reduce m p
  obtain ⟨v,t⟩ := read_int x (q.length-1) s (by omega)
  let r := ((b*a:Int):Rat)
  have nz : r ≠ 0 := by
    have := Int.mul_ne_zero z w
    exact fun h => this (Rat.intCast_inj.mp (h.trans Rat.intCast_zero.symm))
  have h : rat r⁻¹ * cast (b*a) = 1 := by
    change rat r⁻¹ * rat r = rat 1
    rw [mul_rat,Rat.inv_mul_cancel r nz]
  refine ⟨Flags.times r⁻¹ v,?_⟩
  rw [read_scale,t,f,e]
  rw [cast_mul] at h
  grind

end EH26.Sweep.Scalar.Field.Uni.R.Enum
