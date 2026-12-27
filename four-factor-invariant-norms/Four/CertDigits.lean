module

public import Four.CertHints

@[expose] public section

namespace UI4.Small.Cert.Fast

/-- Radix large enough that a bound on the total mass rules out carries. -/
def radix : ℕ := 2^56

/-- A witness for an arbitrary signed sum of terms. Both the integer evaluation
and the real evaluation use the same coefficients, with no uniqueness assumption
on the keys. The natural number bounds the total absolute coefficient mass. -/
inductive Digits (F : ℕ → ℝ) : ℕ → ℤ → ℝ → Prop
  | zero : Digits F 0 0 0
  | term (i : ℕ) (c : ℤ) :
      Digits F c.natAbs (c * (radix:ℤ)^i) ((c:ℝ) * F i)
  | add {a b u v x y} : Digits F a u x → Digits F b v y → Digits F (a+b) (u+v) (x+y)

namespace Digits
variable {F : ℕ → ℝ} {a : ℕ} {u : ℤ} {x : ℝ}

theorem scale (h : Digits F a u x) (t : ℤ) :
    Digits F (t.natAbs*a) (t*u) ((t:ℝ)*x) := by
  induction h with
  | zero => simp only [mul_zero]; exact .zero
  | term i c => simpa only [Int.natAbs_mul,Int.cast_mul,mul_assoc] using term (F := F) i (t*c)
  | add _ _ hp hq => simp only [mul_add]; exact hp.add hq

lemma split (h : Digits F a u x) :
    ∃ c : ℤ, ∃ b v y, c.natAbs ≤ a ∧ u = c + radix * v ∧ x = (c:ℝ) * F 0 + y ∧
      b ≤ a ∧ Digits (fun i => F (i+1)) b v y := by
  induction h with
  | zero => exact ⟨0,0,0,0,by simp,by simp,by simp,by simp,.zero⟩
  | term i t =>
    cases i with
    | zero => exact ⟨t,0,0,0,le_rfl,by simp,by simp,by simp,.zero⟩
    | succ i =>
      refine ⟨0,_,_,_,by simp,?_,?_,le_rfl,.term i t⟩
      · rw [pow_succ]; ring
      · simp
  | add _ _ hp hq =>
    obtain ⟨c,b,v,y,hc,hu,hx,hb,h⟩ := hp
    obtain ⟨d,e,r,z,hd,hw,ht,he,g⟩ := hq
    exact ⟨c+d,b+e,v+r,y+z,(Int.natAbs_add_le _ _).trans (Nat.add_le_add hc hd),
      by rw [hu,hw]; ring, by rw [hx,ht,Int.cast_add]; ring,Nat.add_le_add hb he,h.add g⟩

lemma finite (h : Digits F a u x) : ∃ N : ℕ, ∀ G : ℕ → ℝ, (∀ i < N, G i = F i) →
    Digits G a u x := by
  induction h with
  | zero => exact ⟨0,fun _ _ => .zero⟩
  | term i c =>
    refine ⟨i+1,fun G e => ?_⟩
    rw [← e i (Nat.lt_succ_self _)]
    exact term ..
  | add _ _ hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    exact ⟨max m n,fun G e => (hm G (fun i hi => e i (lt_of_lt_of_le hi (le_max_left ..)))).add
      (hn G (fun i hi => e i (lt_of_lt_of_le hi (le_max_right ..))))⟩

lemma vanishes (h : Digits F a u x) (e : ∀ i, F i = 0) : x = 0 := by
  induction h with
  | zero => rfl
  | term i c => simp [e]
  | add _ _ hp hq => simp [hp,hq]

lemma cancel_aux (N : ℕ) (h : Digits F a u x) (ha : a < radix) (hu : u = 0)
    (e : ∀ i ≥ N, F i = 0) : x = 0 := by
  induction N generalizing F a u x with
  | zero => exact h.vanishes (fun i => e i (Nat.zero_le i))
  | succ N ih =>
    obtain ⟨c,b,v,y,hc,eq,hx,hb,g⟩ := h.split
    have z : v = 0 ∧ c = 0 := by
      rw [show radix = 72057594037927936 from rfl] at ha eq
      omega
    rw [hx,z.2,ih g (lt_of_le_of_lt hb ha) z.1 (fun i hi => e (i+1) (by omega))]
    simp

theorem cancel (h : Digits F a u x) (ha : a < radix) (hu : u = 0) : x = 0 := by
  obtain ⟨N,s⟩ := h.finite
  apply cancel_aux N (s (fun i => if i < N then F i else 0) (fun i hi => if_pos hi)) ha hu
  intro i hi
  exact if_neg (not_lt.mpr hi)

end Digits
end UI4.Small.Cert.Fast
