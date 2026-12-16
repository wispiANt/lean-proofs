module

public import EK.MarkBridge
public import EK.MixedScalar

@[expose] public section


open EK.Finite EK.Finite.Mark
namespace EK.Marks

private def adjust (N L : Rat) :=
  (L/(N-L) - L/(N-L)*((L-1)/(N-L-1)))/2
private def radius2 (N l L : Rat) :=
  ((L/(N-L) + L/(N-L)*((L-1)/(N-L-1)))/2)^2*(l*(N-L)/(L*(N-l)))

private def constants (k : Nat) (y : Rat) : Bool :=
  let t := params k y
  let N : Rat := ↑(4*k-1 : Nat)
  let p := 1-A k
  decide (1+adjust N k ≤ t.A/(S:Rat) ∧
    radius2 N (↑(k-1 : Nat)) k ≤ t.B2/(S:Rat) ∧
    1+adjust N (↑(k+1 : Nat)) ≤ t.C/(S:Rat) ∧
    radius2 N k (↑(k+1 : Nat)) ≤ t.D2/(S:Rat) ∧
    (4*(k:Rat)/(3*k+1))*p ≤ t.p/(S:Rat) ∧
    p*(3*k+1)/(3*k-1) ≤ t.z/(S:Rat)*delta k y*p ∧
    0 < delta k y ∧ 0 < p)

set_option maxHeartbeats 1500000 in
private theorem first : ∀ i : Fin 60, constants (i.val+4) 0 = true := by decide +kernel

private theorem second : constants 4 (4/5) = true := by decide +kernel

private theorem check (k : Nat) (hk : 4 ≤ k) (hz : k ≤ 63) (y : Rat) :
    constants k y = true := by
  have h : constants k 0 = true := by
    simpa [Nat.sub_add_cancel hk] using first ⟨k-4, by omega⟩
  by_cases h4 : k = 4
  · subst k
    by_cases hy : y < 4/5
    · simpa [constants, params, delta, hy, show (0 : Rat) < 4/5 by norm_num] using h
    · simpa [constants, params, delta, hy] using second
  · simpa [constants, params, delta, h4] using h

private theorem bound_sq {N l L : ℕ} (hl : l ≤ L) (hL : L ≤ N) :
    MixedScalar.bound N l L ^ 2 = (radius2 N l L : ℝ) := by
  have hn : (L:ℝ) ≤ N := by exact_mod_cast hL
  have hh : (l:ℝ) ≤ N := by exact_mod_cast hl.trans hL
  unfold MixedScalar.bound MixedScalar.radius MixedScalar.q₂ MixedScalar.q radius2
  rw [mul_pow,Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) (by linarith))
    (mul_nonneg (by positivity) (by linarith)))]
  push_cast
  rfl

private theorem adj_eq (N L : Nat) :
    MixedScalar.shift N L = (adjust N L : ℝ) := by
  unfold MixedScalar.shift MixedScalar.q₂ MixedScalar.q adjust
  push_cast
  rfl

noncomputable def P (k : Nat) := 1-(A k:ℝ)

theorem coeffs (k : Nat) (hk : 4 ≤ k) (hz : k ≤ 63) (y : Rat) :
    let t := params k y
    let N := 4*k-1
    1+MixedScalar.shift N k ≤ val t.A ∧
    MixedScalar.bound N (↑(k-1 : ℕ)) k ^ 2 ≤ val t.B2 ∧
    1+MixedScalar.shift N (↑(k+1 : ℕ)) ≤ val t.C ∧
    MixedScalar.bound N k (↑(k+1 : ℕ)) ^ 2 ≤ val t.D2 ∧
    (4*(k:ℝ)/(3*k+1))*P k ≤ val t.p ∧
    P k*(3*k+1)/(3*k-1) ≤ val t.z*(delta k y:ℝ)*P k ∧
    0 < (delta k y:ℝ) ∧ 0 < P k := by
  have h := check k hk hz y
  simp only [constants,decide_eq_true_eq] at h
  dsimp only
  rw [adj_eq,adj_eq,bound_sq (by omega) (by omega),bound_sq (by omega) (by omega)]
  unfold val P
  obtain ⟨a,b,c,d,e,f,g,h⟩ := h
  replace a := Rat.cast_le (K:=ℝ) |>.mpr a
  replace b := Rat.cast_le (K:=ℝ) |>.mpr b
  replace c := Rat.cast_le (K:=ℝ) |>.mpr c
  replace d := Rat.cast_le (K:=ℝ) |>.mpr d
  replace e := Rat.cast_le (K:=ℝ) |>.mpr e
  replace f := Rat.cast_le (K:=ℝ) |>.mpr f
  replace g := Rat.cast_lt (K:=ℝ) |>.mpr g
  replace h := Rat.cast_lt (K:=ℝ) |>.mpr h
  push_cast at a b c d e f g h ⊢
  exact ⟨a,b,c,d,e,f,g,h⟩

end EK.Marks
