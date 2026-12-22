module

public import EH26.EnumStages

/-! Arbitrarily high degrees from iterated positive square roots of two.
Parity of the constant coefficient ascends a square root by taking the
even/odd norm. Rotating a short relation then forces all coefficients even. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind


theorem val_append (p q : Z) (x : R) :
    val (p ++ q) x = val p x + x ^ p.length * val q x := by
  induction p with
  | nil => simp only [List.nil_append,nil,List.length_nil,Semiring.pow_zero]; grind
  | cons a p ih =>
    rw [List.cons_append,cons,ih,cons,List.length_cons,Semiring.pow_succ]
    grind

def Even (x : R) := ∀ p, val p x = 0 → (2:Int) ∣ eval p 0

theorem even_two : Even (cast 2) := by
  intro p h
  rw [at_int] at h
  have t := cast_inj (h.trans cast_zero.symm)
  cases p with
  | nil => simp [eval]
  | cons a p => rw [eval] at t; rw [eval]; omega

theorem split_square (p : Z) : ∃ q r : Z,
    ∀ y : R, val p y = val q (y*y) + y * val r (y*y) := by
  induction p with
  | nil => exact ⟨[],[],by intro y; simp only [nil]; grind⟩
  | cons a p ih =>
    obtain ⟨q,r,h⟩ := ih
    exact ⟨a::r,q,fun y => by rw [cons,cons,h]; grind⟩

theorem even_sqrt {y : R} (h : Even (y*y)) : Even y := by
  intro p e
  obtain ⟨q,r,k⟩ := split_square p
  rw [k] at e
  let s := zadd (zmul q q) (0::zscale (-1) (zmul r r))
  have f (t : R) : val s t = val q t * val q t - t * val r t * val r t := by
    unfold s
    rw [add_val,cons,scale_val,mul_val,mul_val,cast_zero,cast_neg,cast_one]; grind
  have u := h s (by rw [f]; grind)
  have v := f (cast 0)
  have z := k (cast 0)
  rw [cast_zero,Semiring.zero_mul] at z
  rw [at_int,at_int,at_int,cast_zero] at v
  have eq : eval s 0 = eval p 0 * eval p 0 := by
    apply cast_inj
    rw [cast_mul]
    rw [← cast_zero,at_int,at_int,at_int,cast_zero] at z
    grind
  rw [eq] at u
  by_cases a : 2 ∣ eval p 0
  · exact a
  · have eq' : eval p 0 = 2 * (eval p 0 / 2) + 1 := by omega
    have w : eval p 0 * eval p 0 = 2 * ((eval p 0 / 2) * (eval p 0 + 1)) + 1 := by grind
    omega

theorem rotate {x : R} {n : Nat} (hn : 0 < n) (hx : x ^ n = cast 2) (h : Even x)
    (p : Z) (hp : p.length ≤ n) (s : Z) (u : val (p ++ s) x = 0) : Div 2 p := by
  induction p generalizing s with
  | nil => simp [Div]
  | cons a p ih =>
    have b := h _ u
    rw [List.cons_append,eval,Int.zero_mul,Int.add_zero] at b
    refine List.forall_mem_cons.mpr ⟨b,?_⟩
    obtain ⟨d,rfl⟩ := b
    rw [List.cons_append,cons,cast_mul,val_append,← hx] at u
    let k := n - (p.length+1)
    have z : x ^ p.length * x ^ k * x = x ^ n := by
      rw [← Semiring.pow_add,← Semiring.pow_succ,show p.length+k+1=n by unfold k; simp at hp; omega]
    have nz : x ≠ 0 := by
      intro y
      rw [y,show n = n-1+1 by omega,Semiring.pow_succ,Semiring.mul_zero] at hx
      exact cast_nz (by decide : (2:Int) ≠ 0) hx.symm
    refine ih (by simp at hp; omega) (zadd s (shift [d] k)) ?_
    rw [val_append,add_val,shift_val,cons,nil]
    have m : (val p x + x ^ p.length * (val s x + x ^ k * (cast d + x * 0))) * x = 0 := by grind
    exact (Lean.Grind.Field.of_mul_eq_zero m).resolve_right nz

def High (x : R) (n : Nat) := ∀ p : Z, p.length ≤ n → val p x = 0 → polynomial p = 0

theorem high_of_even {x : R} {n : Nat} (hn : 0 < n) (hx : x ^ n = cast 2)
    (h : Even x) : High x n := by
  intro p l e
  apply Classical.byContradiction; intro u
  obtain ⟨q,m,a⟩ := minimum (x:=x) ⟨p,u,e⟩
  have r : Prime 2 := by
    refine ⟨by decide,fun b c w => ?_⟩
    by_cases i : 2 ∣ b
    · exact .inl i
    by_cases j : 2 ∣ c
    · exact .inr j
    have eq : b*c = 2 * ((b/2)*c + c/2) + 1 := by
      have : b = 2*(b/2)+1 := by omega
      have : c = 2*(c/2)+1 := by omega
      grind
    omega
  exact a 2 r (rotate hn hx h q (Nat.le_trans (m.2 _ ⟨u,e⟩) l) [] (by simpa using m.1.2))

theorem sqrt_exists {x : R} (h : 0 < x) : ∃ y : R, 0 < y ∧ y*y = x := by
  let p : P R := P.X * P.X + P.C (-x)
  have z : p 0 * p (x+1) < 0 := by
    apply OrderedRing.mul_neg_of_neg_of_pos
    · change 0 * (0:R) + -x < 0; grind
    · change 0 < (x+1)*(x+1) + -x
      have := mul_pos h h; have := pos_one; grind
  obtain ⟨y,u,_,v⟩ := ivt p 0 (x+1) (by have := pos_one; grind) z
  change y*y + -x = 0 at v
  exact ⟨y,u,by grind⟩

theorem tower (k : Nat) : ∃ x : R, 0 < x ∧ Even x ∧ ∃ n > k, x ^ n = cast 2 := by
  induction k with
  | zero => exact ⟨cast 2,cast_zero ▸ cast_lt (by decide : (0:Int)<2),even_two,1,by decide,by
      rw [Semiring.pow_one]⟩
  | succ k ih =>
    obtain ⟨x,h,e,n,t,r⟩ := ih
    obtain ⟨y,u,rfl⟩ := sqrt_exists h
    refine ⟨y,u,even_sqrt e,n+n,by omega,?_⟩
    rw [Semiring.pow_add,← r]
    clear t r
    induction n with
    | zero => simp only [Semiring.pow_zero]; grind
    | succ n ih =>
      rw [Semiring.pow_succ,Semiring.pow_succ]
      grind

theorem high (k : Nat) : ∃ x : R, Algebraic x ∧ High x k := by
  obtain ⟨x,_,h,n,l,e⟩ := tower k
  let p := zadd [-2] (shift [1] n)
  have a (y : R) : val p y = y^n - cast 2 := by
    unfold p
    rw [add_val,shift_val,cons,cons,nil,cast_neg,cast_one]
    grind
  refine ⟨x,⟨p,?_,by change val p x = 0; rw [a,e]; grind⟩,fun q t => high_of_even (by omega) e h q (by omega)⟩
  intro z
  have m : val p 0 = 0 := congrArg (fun r : P R => r 0) z
  rw [a,show n=n-1+1 by omega,Semiring.pow_succ,Semiring.mul_zero] at m
  have := cast_nz (by decide : (2:Int) ≠ 0)
  grind

end EH26.Sweep.Scalar.Field.Uni.R.Enum
