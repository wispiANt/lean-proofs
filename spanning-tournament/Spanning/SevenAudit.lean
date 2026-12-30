module

public import Spanning.FiveSideArithmetic

@[expose] public section
namespace Spanning
namespace SevenCheck

private def check : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | i+1, f => f i && check i f

private theorem atIndex {n i : Nat} {f : Nat → Bool} (ok : check n f = true) (lt : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at ok
    by_cases eq : i = n
    · exact eq.symm ▸ ok.1
    exact ih ok.2 (by omega)

private def row (k f l e t : Nat) : Bool :=
  let w := f-k
  let a := (2*(k-7)+1)*f
  let c := f*f+2*((k-10)*(k-e-l)+t*(w+1)+t*(t-1)/2)
  let m := (a-c)/2
  let q := l-w-t
  let g := l-(m-q)/2
  decide (a < c) || (decide (t+f+5 < 2*k) &&
    (decide (m < q) || check (k-4) fun i =>
      let d := i*(i-1)/2 + (if i < k-5 then 5*e else 0)
      let r := i*l+d-i*k
      decide (m+i*k < q+i*(l+t)+d) ||
        (decide (i < k-5) && decide (m < r+g*(k-7-w-t-i)))))

private def audit (k : Nat) :=
  check (k-12) fun w => check (k+w+1) fun l =>
    check 2 fun e => check 9 fun t => row k (k+w) l e t

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
private theorem checked {k : Nat} (hk : 15 ≤ k) (hi : k ≤ 17) : audit k = true := by
  rcases (show k = 15 ∨ k = 16 ∨ k = 17 by omega) with rfl|rfl|rfl <;> decide +kernel

private theorem valid {k f l e t : Nat} (hk : 15 ≤ k) (hi : k ≤ 17)
    (fk : k ≤ f) (hf : f ≤ 2*k-13) (le : l ≤ f) (he : e ≤ 1) (ht : t ≤ 8) :
    row k f l e t = true := by
  have a := atIndex (i := f-k) (checked hk hi) (by omega)
  rw [Nat.add_sub_of_le fk] at a
  exact atIndex (i := t) (atIndex (i := e) (atIndex (i := l) a (by omega)) (by omega)) (by omega)

end SevenCheck

theorem seven_audit {k f l e t i g L R B H J : Nat}
    (hk : 15 ≤ k) (hi : k ≤ 17) (fk : k ≤ f) (hf : f ≤ 2*k-13)
    (le : l ≤ f) (he : e ≤ 1)
    (mass : 2*(L+R+(k-10)*(k-e-l))+f*f ≤ (2*(k-7)+1)*f)
    (cost : 2*(l-g) ≤ R)
    (ext : t*(f-k+1)+t*(t-1)/2+B+H ≤ L)
    (high : t+f+5 < 2*k → l ≤ f-k+t+H)
    (cap : i ≤ k-5) (jr : J ≤ R)
    (first : i*l+i*(i-1)/2+(if i < k-5 then 5*e else 0) ≤ J+i*k)
    (second : i*(l+t)+i*(i-1)/2+(if i < k-5 then 5*e else 0) ≤ J+B+i*k)
    (last : i < k-5 → g*(k-7-(f-k)-t-i)+J ≤ H+R) : False := by
  have ht : t ≤ 8 := by
    have sq : 2*k*f ≤ f*f+k*k := tangent f k
    have ww := Nat.mul_le_mul_left t (show 1 ≤ f-k+1 by omega)
    apply Nat.le_of_not_gt
    intro h
    have prod := Nat.mul_le_mul (show 9 ≤ t by omega) (show 8 ≤ t-1 by omega)
    rcases (show k = 15 ∨ k = 16 ∨ k = 17 by omega) with rfl|rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_one] at * <;> omega
  let a := (2*(k-7)+1)*f
  let c := f*f+2*((k-10)*(k-e-l)+t*(f-k+1)+t*(t-1)/2)
  let m := (a-c)/2
  let q := l-(f-k)-t
  have bound : B+H+R ≤ m := by unfold m a c; omega
  have h := SevenCheck.valid hk hi fk hf le he ht
  unfold SevenCheck.row at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with bad|⟨small,bad|ok⟩
  · omega
  · have := high small
    omega
  have := high small
  have lower : l-(m-q)/2 ≤ g := by unfold q; omega
  have pay := Nat.mul_le_mul_right (k-7-(f-k)-t-i) lower
  have test := SevenCheck.atIndex (i := i) ok (by omega)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with bad|⟨lt,bad⟩
  · unfold m q a c at *
    omega
  have := last lt
  unfold m q a c at *
  omega

end Spanning
