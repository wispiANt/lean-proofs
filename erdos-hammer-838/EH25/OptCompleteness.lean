module

public import EH25.OptCuts

/-! The power tests in the geometric hypotheses are genuine strict cuts.
They are equivalent to separating the numerical sequence by a fixed rational
margin on a tail. This works regardless of whether the limit is rational. -/

@[expose] public section
namespace EH25.Opt.Log.Bit

variable {a : Bit} {f : Seq} {x y z : Rat}

private theorem between (hx : 0 ≤ x) (h : x < y) (d : Nat) (hd : 0 < d) :
    ∃ p q : Nat, 0 < p ∧ x*p*d < q ∧ (q:Rat) < y*p*d := by
  have he := Rat.mul_pos ((Rat.lt_iff_sub_pos ..).mp h) (Rat.natCast_pos.mpr hd)
  obtain ⟨p,_,hp,hp'⟩ := huge _ 1 he 0
  have hz := Rat.mul_nonneg (Rat.mul_nonneg hx (Rat.natCast_nonneg (a:=p)))
    (Rat.natCast_nonneg (a:=d))
  obtain ⟨u,v⟩ := Erdos838.Core.one_floor (x*p*d) 1 hz
  rw [Rat.natCast_ofNat,Rat.mul_one] at u v
  refine ⟨p,(x*p*d).floor.toNat+1,hp,?_⟩
  rw [Rat.natCast_add,Rat.natCast_ofNat]
  exact ⟨v,by grind⟩

theorem Match.test_left (h : a.Match f) {p q : Nat} (t : a.p^p ≤ (1/2:Rat)^q)
    (N : Nat) (b : ∀ n ≥ N, f n ≤ z) : (q:Rat) ≤ z*p*a.d := by
  have c := (power_order h.pos h.unit (by decide +kernel) (by decide +kernel) t).trans
    (h.same.1.scale Rat.natCast_nonneg)
  have e := norm_limit c (N+1) (q-z*p*a.d) (by
    intro n hn
    have v := Rat.mul_le_mul_of_nonneg_right (b n (by omega))
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=p))
        (Rat.natCast_nonneg (a:=a.d))) (Rat.le_of_lt (norm_pos n (by omega))))
    change _ ≤ q*norm n - p*(a.d*f n*norm n)
    grind)
  grind

theorem Match.test_right (h : a.Match f) {p q : Nat} (t : (1/2:Rat)^q ≤ a.p^p)
    (N : Nat) (b : ∀ n ≥ N, z ≤ f n) : z*p*a.d ≤ q := by
  have c := (h.same.2.scale Rat.natCast_nonneg).trans
    (power_order (by decide +kernel) (by decide +kernel) h.pos h.unit t)
  have e := norm_limit c (N+1) (z*p*a.d-q) (by
    intro n hn
    have v := Rat.mul_le_mul_of_nonneg_right (b n (by omega))
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=p))
        (Rat.natCast_nonneg (a:=a.d))) (Rat.le_of_lt (norm_pos n (by omega))))
    change _ ≤ p*(a.d*f n*norm n) - q*norm n
    grind)
  grind

private theorem room {u v : Rat} (h : x*u < v) (hp : 0 < u) :
    ∃ y : Rat, x < y ∧ y*u < v := by
  have e : x < v/u := (Rat.lt_div_iff hp).mpr h
  refine ⟨(x+v/u)/2,?_,(Rat.lt_div_iff hp).mp ?_⟩
  all_goals
    have := Rat.div_mul_cancel (a:=x+v/u) (b:=2) (by decide)
    grind

theorem Match.lower_iff (h : a.Match f) (z : Rat) :
    a.Lower z ↔ ∃ y : Rat, z < y ∧ ∃ N : Nat, ∀ n ≥ N, y ≤ f n := by
  constructor
  · rintro ⟨p,q,hp,e,t⟩
    have u := Rat.mul_pos (Rat.natCast_pos.mpr hp) (Rat.natCast_pos.mpr h.den)
    rw [Rat.mul_assoc] at e
    obtain ⟨y,hy,v⟩ := room e u
    rw [← Rat.mul_assoc] at v
    obtain ⟨N,_,l⟩ := h.lower (show a.Lower y from ⟨p,q,hp,v,t⟩)
    exact ⟨y,hy,N,fun n hn => Rat.le_of_lt (l n hn)⟩
  · rintro ⟨y,hy,N,b⟩
    by_cases hz : 0 ≤ z
    · obtain ⟨p,q,hp,e,t⟩ := between hz hy a.d h.den
      refine ⟨p,q,hp,e,?_⟩
      rcases Rat.le_total (a:=a.p^p) (b:=(1/2:Rat)^q) with i | i
      · exact i
      · exact False.elim ((Rat.not_le.mpr t) (h.test_right i N b))
    · have hd := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp hz) (Rat.natCast_pos.mpr h.den)
      exact ⟨1,0,by decide,by simp; grind,by rw [Rat.pow_one,Rat.pow_zero]; exact h.unit⟩

theorem Match.upper_iff (h : a.Match f) (z : Rat) :
    a.Upper z ↔ ∃ y : Rat, y < z ∧ ∃ N : Nat, ∀ n ≥ N, f n ≤ y := by
  constructor
  · rintro ⟨p,q,hp,e,t⟩
    have u := Rat.mul_pos (Rat.natCast_pos.mpr hp) (Rat.natCast_pos.mpr h.den)
    have j : (-z)*((p:Rat)*a.d) < -(q:Rat) := by grind
    obtain ⟨y,hy,v⟩ := room j u
    obtain ⟨N,_,l⟩ := h.upper (show a.Upper (-y) from ⟨p,q,hp,by grind,t⟩)
    exact ⟨-y,by grind,N,fun n hn => Rat.le_of_lt (l n hn)⟩
  · rintro ⟨y,hy,N,b⟩
    have e := h.test_left (p:=1) (q:=0) (by rw [Rat.pow_one,Rat.pow_zero]; exact h.unit) N b
    have hz : 0 ≤ y := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr h.den)
      simp only [Rat.natCast_ofNat,Rat.mul_one] at e
      rw [Rat.zero_mul]
      exact e
    obtain ⟨p,q,hp,v,t⟩ := between hz hy a.d h.den
    refine ⟨p,q,hp,t,?_⟩
    rcases Rat.le_total (a:=(1/2:Rat)^q) (b:=a.p^p) with i | i
    · exact i
    · exact False.elim ((Rat.not_le.mpr v) (h.test_left i N b))

end EH25.Opt.Log.Bit
