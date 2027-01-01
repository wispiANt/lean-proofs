module
public import ExtentGap.Split

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m k : ℕ} {P : Bits n → ℂ}

def quotientPhase (P : Bits n → ℂ) (d x : Bits n) := P (add x d) / P x

theorem QPhase.ne {P : Bits n → ℂ} (h : QPhase P) (x) : P x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.norm]; norm_num)

theorem QPhase.conj_mul (h : QPhase P) (x) : star (P x) * P x = 1 := by
  rw [mul_comm]
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm]
  simp

theorem quotient_mul (h : QPhase P) (d x) :
    quotientPhase P d x * P x = P (add x d) := div_mul_cancel₀ _ (h.ne x)

theorem quotient_star (h : QPhase P) (d x) :
    quotientPhase P d x = star (P x) * P (add x d) := by
  apply mul_right_cancel₀ (h.ne x)
  rw [quotient_mul h,mul_right_comm,h.conj_mul,one_mul]

theorem quotient_add (h : QPhase P) (d e x) :
    quotientPhase P (add d e) x = quotientPhase P e (add x d) * quotientPhase P d x := by
  apply mul_right_cancel₀ (h.ne x)
  rw [quotient_mul h,mul_assoc,quotient_mul h,quotient_mul h,xor_assoc]

theorem quotient_flip (h : QPhase P) {d e x : Bits n}
    (hne : quotientPhase P d (add x e) ≠ quotientPhase P d x) :
    ∀ y, quotientPhase P d (add y e) = -quotientPhase P d y := by
  obtain ⟨b,a,ha,he⟩ := h.derivative d
  have hf (u) : quotientPhase P d u = phase (a u) * iphase b := by
    rw [quotientPhase,he,mul_div_cancel_left₀ _ (h.ne u)]
  have hb : (a origin ^^ a e) = true := by
    by_contra hh
    have hh0 : (a origin ^^ a e) = false := Bool.eq_false_iff.mpr hh
    apply hne
    rw [hf,hf,ha.step,Bool.xor_assoc,hh0,Bool.xor_false]
  intro y
  rw [hf,hf,ha.step,Bool.xor_assoc,hb]
  cases a y <;> simp [phase,sign]

def nulls (A : Bits n → Bits m) (d : Bits n) := A d = A origin

theorem AffineMap.same {A : Bits n → Bits m} (h : AffineMap A) (x y) :
    nulls A (add x y) ↔ A x = A y := by
  have hh := h x y origin
  rw [add_origin] at hh
  unfold nulls
  rw [hh,xor_comm _ (A origin),unique_shift,add_same,unique_shift,add_origin,eq_comm]

theorem AffineMap.invariant {A : Bits n → Bits m} (h : AffineMap A) {d} (hd : nulls A d)
    (x) : A (add x d) = A x := by
  apply (h.same _ _).mp
  rw [xor_comm _ x,add_cancel]
  exact hd

theorem AffineMap.closed {A : Bits n → Bits m} (h : AffineMap A) : ClosedBits (nulls A) :=
  ⟨rfl,fun _ _ hx hy => (h.same _ _).mpr (Eq.trans hx (Eq.symm hy))⟩

def radical (P : Bits n → ℂ) (A : Bits n → Bits m) (B : Bits n → Bits k) (d : Bits n) :=
  nulls B d ∧ ∀ x e, nulls A e → quotientPhase P d (add x e) = quotientPhase P d x

theorem radical_closed {A : Bits n → Bits m} {B : Bits n → Bits k}
    (h : QPhase P) (hb : AffineMap B) : ClosedBits (radical P A B) := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro x e _
    simp [quotientPhase,h.ne]
  · rintro d f ⟨hd,hd'⟩ ⟨hf,hf'⟩
    refine ⟨hb.closed.2 _ _ hd hf,?_⟩
    intro x e he
    rw [quotient_add h,quotient_add h,hd' _ _ he,xor_assoc,xor_comm e,← xor_assoc,hf' _ _ he]

def sumSpace (p q : Bits n → Prop) (x : Bits n) := ∃ a b, p a ∧ q b ∧ add a b = x

theorem sum_closed {p q : Bits n → Prop} (hp : ClosedBits p) (hq : ClosedBits q) :
    ClosedBits (sumSpace p q) := by
  refine ⟨⟨origin,origin,hp.1,hq.1,add_origin _⟩,?_⟩
  rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
  exact ⟨_,_,hp.2 _ _ ha hc,hq.2 _ _ hb hd,exchange _ _ _ _⟩

end ExtentGap
