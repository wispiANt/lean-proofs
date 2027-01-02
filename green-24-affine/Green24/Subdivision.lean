module

public import Green24.ConeReduction

@[expose] public section

namespace Green24.Cone

def zero : Ray := ⟨0,0,0,0,0,0,0⟩


theorem scale_mul (k j : Int) (p : Ray) : scale (k*j) p=scale k (scale j p) := by
  simp [scale,Int.mul_assoc]

theorem scale_add (k : Int) (p q : Ray) :
    scale k (add p q)=add (scale k p) (scale k q) := by
  simp [scale,add,Int.mul_add]

theorem scale_sum (k j : Int) (p : Ray) :
    scale (k+j) p=add (scale k p) (scale j p) := by
  simp [scale,add,Int.add_mul]

theorem add_four (p q t u : Ray) : add (add p q) (add t u)=add (add p t) (add q u) := by
  simp [add,Int.add_left_comm,Int.add_comm]

theorem Span.mono {R S : List Ray} (h : ∀ p ∈ R, p ∈ S) {p} (t : Span R p) : Span S p := by
  induction t with
  | zero => exact .zero
  | ray he => exact .ray (h _ he)
  | plus _ _ a b => exact .plus a b
  | mul k _ a => exact .mul k a
  | cancel k _ a => exact .cancel k a

/-- Extract the coefficient of one generator, clearing its denominator. -/
theorem extract {x p : Ray} {R : List Ray} (h : Span (x::R) p) :
    ∃ k a q, 0 < k ∧ 0 ≤ a ∧ Span R q ∧ scale k p = add (scale a x) q := by
  induction h with
  | zero =>
    exact ⟨1,0,zero,by decide,by decide,.zero,by simp [scale,add,zero]⟩
  | @ray p e =>
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨1,1,zero,by decide,by decide,.zero,by simp [zero,scale,add]⟩
    exact ⟨1,0,p,by decide,by decide,.ray e,by simp [scale,add]⟩
  | @plus p q _ _ hp hq =>
    obtain ⟨k,a,u,kp,ap,hu,ep⟩ := hp
    obtain ⟨l,b,v,lp,bp,hv,eq⟩ := hq
    refine ⟨k*l,l*a+k*b,add (scale l u) (scale k v),Int.mul_pos kp lp,
      Int.add_nonneg (Int.mul_nonneg (by omega) ap) (Int.mul_nonneg (by omega) bp),
      .plus (.mul (by omega) hu) (.mul (by omega) hv),?_⟩
    rw [scale_add,Int.mul_comm k l,scale_mul l k p,ep,scale_add,
      Int.mul_comm l k,scale_mul k l q,eq,scale_add,scale_sum,scale_mul l a,scale_mul k b,add_four]
  | @mul p t tp _ ih =>
    obtain ⟨k,a,q,kp,ap,hq,e⟩ := ih
    refine ⟨k,t*a,scale t q,kp,Int.mul_nonneg tp ap,.mul tp hq,?_⟩
    rw [← scale_mul,Int.mul_comm k t,scale_mul,e,scale_add,scale_mul]
  | @cancel p t tp _ ih =>
    obtain ⟨k,a,q,kp,ap,hq,e⟩ := ih
    exact ⟨k*t,a,q,Int.mul_pos kp tp,ap,hq,by rw [scale_mul]; exact e⟩

private theorem left_half {x y z p q : Ray} {R : List Ray} {r s d a b k : Int}
    (mid : scale d z = add (scale r x) (scale s y)) (dr : 0 < d) (hr : 0 < r)
    (hk : 0 < k) (ha : 0 ≤ a) (rem : a*s ≤ r*b)
    (eq : scale k p=add (add (scale a x) (scale b y)) q)
    (hq : Span R q) : Span (z::y::R) p := by
  have e : scale (r*k) p=add (add (scale (a*d) z) (scale (r*b-a*s) y)) (scale r q) := by
    rw [scale_mul r k,eq,scale_add,scale_mul a d,mid]
    simp only [scale,add,Ray.mk.injEq]
    exact ⟨by grind,by grind,by grind,by grind,by grind,by grind,by grind⟩
  apply Span.cancel (Int.mul_pos hr hk)
  rw [e]
  exact .plus (.plus (.mul (Int.mul_nonneg ha (by omega)) (.ray (by simp)))
    (.mul (by omega) (.ray (by simp)))) (.mul (by omega) (hq.mono (by intro z hz; simp [hz])))

theorem subdivision {x y z p : Ray} {R : List Ray} {r s d : Int}
    (mid : scale d z = add (scale r x) (scale s y))
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (h : Span (x::y::R) p) : Span (z::y::R) p ∨ Span (z::x::R) p := by
  obtain ⟨k,a,q,kp,ap,hq,e⟩ := extract h
  obtain ⟨l,b,t,lp,bp,ht,g⟩ := extract hq
  have eq : scale (l*k) p = add (add (scale (l*a) x) (scale b y)) t := by
    rw [scale_mul,e,scale_add,g,scale_mul]
    simp [add,Int.add_assoc]
  by_cases le : l*a*s ≤ r*b
  · exact .inl (left_half mid hd hr (Int.mul_pos lp kp) (Int.mul_nonneg (by omega) ap) le eq ht)
  have swapped : scale d z=add (scale s y) (scale r x) := by rw [mid]; simp [add,Int.add_comm]
  have e' : scale (l*k) p = add (add (scale b y) (scale (l*a) x)) t := by
    rw [eq]; simp [add,Int.add_comm]
  have vt : b*r ≤ s*(l*a) := by rw [Int.mul_comm b,Int.mul_comm s]; omega
  exact .inr (left_half swapped hd hs (Int.mul_pos lp kp) bp vt e' ht)

def Certified (both : Bool) (R : List Ray) := ∀ p, Span R p → Covered both p

theorem Certified.of_leaf {both : Bool} {R : List Ray} (s : Strategy) (h : leaf both s R=true) :
    Certified both R := fun _ hp => ⟨s,leaf_sound h hp⟩

theorem Certified.split {both : Bool} {x y z : Ray} {R : List Ray} {r s d : Int}
    (mid : scale d z = add (scale r x) (scale s y))
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (A : Certified both (z::y::R)) (B : Certified both (z::x::R)) :
    Certified both (x::y::R) :=
  fun p hp => (subdivision mid hd hr hs hp).elim (A p) (B p)

end Green24.Cone
