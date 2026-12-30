module

public import Init

@[expose] public section
namespace Spanning
namespace SixCheck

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

private def test (k h u c b : Nat) : Bool :=
  let r := h+u+c
  let e := min 1 (u+6-(k+h))
  let v := min (h-3) (c-b)
  let a := (c+3)*h+(k+2+r)*(c-b)+v
  let d := 3+(k-3-e)+(2*k+3)*(c-b)
  let z := min ((k+2)*b) (min ((k+2+r)*b-2*k*b) ((k+2)*b+(r-(2*k-1))-b))
  let lhs := r*r + 2*(d+(6-h)*u+(k+h-6))
  let rhs := r + 2*(a+(k+2)*u+z)
  let p := min b ((rhs-lhs)/2)
  decide (rhs < lhs) ||
    decide (2*(a+r*b+(k+2+r)*u)+r+b <
      r*r+2*(d+(h+1)*b+(k-5-e)*(b-p)+min (k-5-e) (u-5)*p+2*k*u)+b*b)

private def verify (k h : Nat) : Bool :=
  check k fun c =>
    check (2*k+5-h-c-(k+h-6)) fun j =>
      check (c+1) fun b => test k h (k+h-6+j) c b

set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

private theorem checked {k h : Nat} (hk : 13 ≤ k) (hi : k ≤ 17) (lo : 3 ≤ h) (hx : h ≤ 6) :
    verify k h = true := by
  have kk : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by omega
  have hh : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases kk with rfl|rfl|rfl|rfl|rfl <;> rcases hh with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem mono {a A b p P i : Nat} (ha : a ≤ A) (pp : p ≤ P) (pb : P ≤ b) :
    a*(b-P)+min a i*P ≤ A*(b-p)+min A i*p := by
  have eq : b-p = b-P+(P-p) := by omega
  have ep : P = P-p+p := by omega
  have le := Nat.mul_le_mul_right (b-P) ha
  have le' := Nat.mul_le_mul_right (P-p) (show min a i ≤ A by omega)
  have le'' := Nat.mul_le_mul_right p (show min a i ≤ min A i by omega)
  have split : min a i*P = min a i*(P-p)+min a i*p := by
    rw [← Nat.mul_add,← ep]
  rw [eq,Nat.mul_add,split]
  omega

private theorem accepted {k h u c b e v : Nat} (hk : 13 ≤ k) (hi : k ≤ 17) (lo : 3 ≤ h)
    (hx : h ≤ 6) (hu : k+h+e ≤ u+6) (hc : c < k) (hb : b+v ≤ c) (hr : h+u+c ≤ 2*k+4) :
    test k h u c b = true := by
  have chk := atIndex (checked hk hi lo hx) hc
  have idx := atIndex (i := u-(k+h-6)) chk (by omega)
  rw [show k+h-6+(u-(k+h-6)) = u by omega] at idx
  exact atIndex (i := b) idx (by omega)

end SixCheck

open SixCheck
set_option maxHeartbeats 600000

/-- The two block estimates are monotone in the exceptional counts.
Eliminate those counts first, then check the remaining bounded sizes. -/
theorem upper_arithmetic {k h u c r b v p e A U C Z : Nat}
    (hk : 13 ≤ k) (hi : k ≤ 17) (part : h+u+c = r) (hr : r ≤ 2*k+4)
    (hc : c < k) (hv : v+3 ≤ h) (hx : h ≤ 6) (hb : b+v ≤ c)
    (hp : p ≤ b) (he : e ≤ 1) (hu : k+h+e ≤ u+6)
    (count : r*r = 2*(A+U+C+Z)+r)
    (ax : A+v+3 ≤ (c+3)*h)
    (uy : U+(6-h)*u+(k+h-6)+(k+v-3-e) ≤ (k+2)*u)
    (cw : C+(2*k+3)*(c-b-v)+2*k*v ≤ (k+2+r)*(c-b))
    (zb : Z+2*k*b+p ≤ (k+2+r)*b)
    (ze : Z+b+p ≤ (k+2)*b+(r-(2*k-1)))
    (zcap : Z+p ≤ (k+2)*b)
    (combined : 2*(Z+U+(h+1)*b+(k-5-e)*(b-p)+min (k-5-e) (u-5)*p+2*k*u+(k+v-3-e))+b*b ≤
      2*(r*b+(k+2+r)*u)+b) : False := by
  subst r
  let r := h+u+c
  let E := min 1 (u+6-(k+h))
  let V := min (h-3) (c-b)
  let a := (c+3)*h+(k+2+r)*(c-b)+V
  let d := 3+(k-3-E)+(2*k+3)*(c-b)
  let z := min ((k+2)*b) (min ((k+2+r)*b-2*k*b) ((k+2)*b+(r-(2*k-1))-b))
  let lhs := r*r + 2*(d+(6-h)*u+(k+h-6))
  let rhs := r + 2*(a+(k+2)*u+z)
  let P := min b ((rhs-lhs)/2)
  have ee : e ≤ E := by exact Nat.le_min.mpr ⟨he,by omega⟩
  have vv : v ≤ V := by exact Nat.le_min.mpr ⟨by omega,by omega⟩
  have zle : Z+p ≤ z := by exact Nat.le_min.mpr ⟨zcap,Nat.le_min.mpr ⟨by unfold r; omega,by unfold r; omega⟩⟩
  have w : (2*k+3)*(c-b) = (2*k+3)*(c-b-v)+2*k*v+3*v := by
    rw [Nat.add_assoc _ (2*k*v),← Nat.add_mul,← Nat.mul_add,
      Nat.sub_add_cancel (show v ≤ c-b by omega)]
  have E1 : E ≤ 1 := Nat.min_le_left _ _
  have ac : A+C+d ≤ a+(k+v-3-e) := by unfold a d r; omega -splitMinMax
  have ok : lhs+2*p ≤ rhs := by unfold lhs rhs r; omega -splitMinMax -splitNatSub
  have lower : p ≤ P := by exact Nat.le_min.mpr ⟨hp,by omega -splitMinMax⟩
  have upper : P ≤ b := Nat.min_le_left _ _
  have charge := SixCheck.mono (i := u-5) (show k-5-E ≤ k-5-e by omega -splitMinMax) lower upper
  have result := SixCheck.accepted hk hi (by omega -splitMinMax) hx hu hc hb hr
  change (decide (rhs < lhs) || decide (2*(a+r*b+(k+2+r)*u)+r+b <
      r*r+2*(d+(h+1)*b+(k-5-E)*(b-P)+min (k-5-E) (u-5)*P+2*k*u)+b*b)) = true at result
  rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at result
  clear ax uy cw zb ze zcap w zle ee vv E1 lower upper
  unfold r at result
  omega -splitMinMax -splitNatSub

end Spanning
